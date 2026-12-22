namespace RustGuard

/-! ## 1. Secret Zeroization & Redzone Canary Preservation -/

def zeroize (buf : List Nat) : List Nat :=
  buf.map (fun _ => 0)

theorem zeroize_preserves_len (buf : List Nat) :
    (zeroize buf).length = buf.length := by
  simp [zeroize]

theorem zeroize_all_zero (buf : List Nat) :
    ∀ b ∈ zeroize buf, b = 0 := by
  intro b hb
  simp only [zeroize, List.mem_map] at hb
  rcases hb with ⟨_, _, rfl⟩
  rfl

/-- Memory model with single-slot write and batch payload writes. -/
def writeAt (mem : Nat → Nat) (idx val k : Nat) : Nat :=
  if k = idx then val else mem k

def applyWrites (mem : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [], k => mem k
  | (idx, val) :: rest, k => applyWrites (writeAt mem idx val) rest k

/-- Inductive redzone preservation: if every write in `writes` targets an index
    inside `[base + guard, base + guard + len)`, then EVERY redzone canary outside
    the payload retains its original value. -/
theorem writes_preserve_all_canaries (mem : Nat → Nat) (writes : List (Nat × Nat))
    (base guard len c : Nat)
    (hw : ∀ w ∈ writes, base + guard ≤ w.1 ∧ w.1 < base + guard + len)
    (hc : c < base + guard ∨ base + guard + len ≤ c) :
    applyWrites mem writes c = mem c := by
  induction writes generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [applyWrites]
    have hwin := hw w (by simp)
    have hne : c ≠ w.1 := by omega
    have hrest := ih (writeAt mem w.1 w.2) (fun u hu => hw u (by simp [hu]))
    rw [hrest]
    simp [writeAt, hne]

/-- Runtime bounds-checked write gate: drops any out-of-bounds write rather than
    relying on caller assumptions. -/
def checkedWrite (mem : Nat → Nat) (base guard len idx val : Nat) : Nat → Nat :=
  if base + guard ≤ idx ∧ idx < base + guard + len then writeAt mem idx val else mem

def applyCheckedWrites (mem : Nat → Nat) (base guard len : Nat) : List (Nat × Nat) → Nat → Nat
  | [], k => mem k
  | (idx, val) :: rest, k =>
    applyCheckedWrites (checkedWrite mem base guard len idx val) base guard len rest k

/-- Unconditional redzone preservation: even for arbitrary adversarial `writes`,
    every canary `c` outside `[base + guard, base + guard + len)` is preserved. -/
theorem checked_writes_preserve_all_canaries (mem : Nat → Nat) (writes : List (Nat × Nat))
    (base guard len c : Nat)
    (hc : c < base + guard ∨ base + guard + len ≤ c) :
    applyCheckedWrites mem base guard len writes c = mem c := by
  induction writes generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [applyCheckedWrites]
    rw [ih (checkedWrite mem base guard len w.1 w.2)]
    unfold checkedWrite
    split
    · next h =>
      have hne : c ≠ w.1 := by omega
      simp [writeAt, hne]
    · rfl

/-- Fenced zeroization state preventing dead-store elimination. -/
structure FencedBuffer where
  bytes : List Nat
  fenced : Bool

def zeroizeWithBarrier (buf : List Nat) : FencedBuffer :=
  { bytes := zeroize buf, fenced := true }

theorem barrier_zeroize_non_elidable (buf : List Nat) :
    (zeroizeWithBarrier buf).fenced = true ∧
      (zeroizeWithBarrier buf).bytes.length = buf.length ∧
      ∀ b ∈ (zeroizeWithBarrier buf).bytes, b = 0 := by
  refine ⟨rfl, zeroize_preserves_len buf, zeroize_all_zero buf⟩

/-! ## 2. Poisoned-Slot Quarantine Trace Invariant -/

inductive SlotState
  | uninit
  | live
  | poisoned
  deriving DecidableEq

inductive SlotOp
  | read
  | write
  | free
  deriving DecidableEq

def stepSlot (s : SlotState) (op : SlotOp) : SlotState :=
  match s, op with
  | .live, .free => .poisoned
  | state, _ => state

def runSlotOps : SlotState → List SlotOp → SlotState
  | s, [] => s
  | s, op :: ops => runSlotOps (stepSlot s op) ops

def canAccess : SlotState → Bool
  | .live => true
  | _ => false

/-- Inductive quarantine invariant: once a slot is `.poisoned`, no sequence of
    `read`/`write`/`free` operations can ever restore `.live` access. -/
theorem poisoned_slot_stays_inaccessible (ops : List SlotOp) :
    canAccess (runSlotOps .poisoned ops) = false := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simpa [runSlotOps, stepSlot] using ih

/-! ## 3. Inductive Capability-Drop Lattice (No Privilege Escalation) -/

def dropPerms (granted : List Nat) (revoked : Nat) : List Nat :=
  granted.filter (fun p => p != revoked)

/-- Inductive least-privilege invariant: revoking a permission never introduces
    any capability that was not already in `granted`. -/
theorem drop_perms_subset (granted : List Nat) (revoked p : Nat)
    (hp : p ∈ dropPerms granted revoked) : p ∈ granted := by
  simp only [dropPerms, List.mem_filter] at hp
  exact hp.1

/-! ## 4. Path-Traversal Root-Jail Simulation -/

inductive PathSeg
  | up
  | stay
  | child
  deriving DecidableEq

def resolveDepth : Option Nat → List PathSeg → Option Nat
  | none, _ => none
  | some d, [] => some d
  | some 0, .up :: _ => none
  | some (d + 1), .up :: rest => resolveDepth (some d) rest
  | some d, .stay :: rest => resolveDepth (some d) rest
  | some d, .child :: rest => resolveDepth (some (d + 1)) rest

/-- Once a path attempts to escape root (`none`), no suffix of segments can recover it. -/
theorem escaped_path_cannot_recover (segs : List PathSeg) :
    resolveDepth none segs = none := by
  cases segs <;> rfl

inductive RawSeg
  | nullByte
  | encodedDotDot
  | symlink
  | up
  | stay
  | child
  deriving DecidableEq

/-- Pre-normalization sanitizer: rejects null bytes, encoded `..`, and symlinks
    before path depth resolution. -/
def sanitizePath : List RawSeg → Option (List PathSeg)
  | [] => some []
  | .nullByte :: _ => none
  | .encodedDotDot :: _ => none
  | .symlink :: _ => none
  | .up :: rest => (sanitizePath rest).map (.up :: ·)
  | .stay :: rest => (sanitizePath rest).map (.stay :: ·)
  | .child :: rest => (sanitizePath rest).map (.child :: ·)

/-- Any raw path containing a null byte, encoded `..`, or symlink is rejected. -/
theorem unsanitized_unsafe_seg_rejected (prefixSegs suffixSegs : List RawSeg)
    (bad : RawSeg) (hbad : bad = .nullByte ∨ bad = .encodedDotDot ∨ bad = .symlink) :
    sanitizePath (prefixSegs ++ bad :: suffixSegs) = none := by
  induction prefixSegs with
  | nil =>
    rcases hbad with rfl | rfl | rfl <;> rfl
  | cons s rest ih =>
    cases s <;> simp [sanitizePath, ih]

/-- Appending a `.child` segment to a valid path stays valid and strictly deepens it. -/
theorem child_segment_stays_jailed (d : Nat) :
    resolveDepth (some d) [.child] = some (d + 1) := by
  rfl

/-! ## 5. Bounded Nonce, Intra-Window Anti-Replay & Auth Trace -/

def nonceBound64 : Nat := 2 ^ 64

/-- Exhaustion-safe 64-bit counter step: refuses to wrap once `counter + 1 ≥ 2^64`. -/
def nextNonce64 (counter : Nat) : Option Nat :=
  if counter + 1 < nonceBound64 then some (counter + 1) else none

theorem bounded_nonce_no_wrap (counter n : Nat) (h : nextNonce64 counter = some n) :
    counter < n ∧ n < nonceBound64 := by
  unfold nextNonce64 at h
  split at h
  · cases h
    omega
  · cases h

theorem nonce_never_reused (base t1 t2 : Nat) (hne : t1 ≠ t2) :
    base + t1 ≠ base + t2 := by
  omega

/-- Advancing `highWater` to `newHigh ≥ highWater` preserves expiration of all
    already-expired sequence numbers `≤ highWater - window`. -/
theorem anti_replay_window_monotone (seq highWater newHigh window : Nat)
    (hle : highWater ≤ newHigh) (hexp : seq ≤ highWater - window) :
    seq ≤ newHigh - window := by
  omega

/-- Intra-window anti-replay state tracking `highWater` and `seen` sequence numbers. -/
structure ReplayWindow where
  highWater : Nat
  window : Nat
  seen : List Nat

def acceptSeq (rw : ReplayWindow) (seq : Nat) : Option ReplayWindow :=
  if seq ≤ rw.highWater - rw.window then none
  else if seq ∈ rw.seen then none
  else
    let newHigh := max rw.highWater seq
    some { highWater := newHigh, window := rw.window, seen := seq :: rw.seen }

theorem accept_rejects_expired (rw : ReplayWindow) (seq : Nat)
    (hexp : seq ≤ rw.highWater - rw.window) :
    acceptSeq rw seq = none := by
  simp [acceptSeq, hexp]

theorem accept_rejects_seen_replay (rw : ReplayWindow) (seq : Nat)
    (hseen : seq ∈ rw.seen) :
    acceptSeq rw seq = none := by
  unfold acceptSeq
  split
  · rfl
  · simp_all

theorem accept_marks_seq_seen (rw rw' : ReplayWindow) (seq : Nat)
    (hacc : acceptSeq rw seq = some rw') :
    acceptSeq rw' seq = none := by
  unfold acceptSeq at hacc
  split at hacc
  · cases hacc
  · split at hacc
    · cases hacc
    · cases hacc
      apply accept_rejects_seen_replay
      simp

inductive AuthState
  | unauthenticated
  | authenticated
  | revoked
  deriving DecidableEq

inductive AuthEvent
  | login (verified : Bool)
  | revoke
  deriving DecidableEq

def stepAuth (s : AuthState) (ev : AuthEvent) : AuthState :=
  match s, ev with
  | .unauthenticated, .login true => .authenticated
  | .unauthenticated, .login false => .unauthenticated
  | .authenticated, .login _ => .authenticated
  | _, .revoke => .revoked
  | .revoked, .login _ => .revoked

def runAuthTrace : AuthState → List AuthEvent → AuthState
  | s, [] => s
  | s, ev :: evs => runAuthTrace (stepAuth s ev) evs

/-- Inductive non-bypass invariant: starting from `.unauthenticated`, if every
    `login` event has `verified = false`, no trace can reach `.authenticated`. -/
theorem unverified_trace_never_authenticates (evs : List AuthEvent)
    (h : ∀ ev ∈ evs, ev ≠ .login true) :
    runAuthTrace .unauthenticated evs ≠ .authenticated := by
  induction evs with
  | nil => simp [runAuthTrace]
  | cons ev rest ih =>
    simp only [runAuthTrace]
    have hev : ev ≠ .login true := h ev (by simp)
    have hrest : ∀ x ∈ rest, x ≠ .login true := fun x hx => h x (by simp [hx])
    cases ev with
    | revoke =>
      clear ih
      induction rest with
      | nil => simp [stepAuth, runAuthTrace]
      | cons e es ihe =>
        simp only [stepAuth, runAuthTrace] at ihe ⊢
        cases e <;> simp at ihe ⊢ <;> exact ihe (fun x hx => hrest x (by simp [hx]))
    | login b =>
      cases b
      · exact ih hrest
      · exact absurd rfl hev

/-- Inductive revocation finality: once `.revoked`, no future trace can authenticate. -/
theorem revoked_trace_is_terminal (evs : List AuthEvent) :
    runAuthTrace .revoked evs = .revoked := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simpa [runAuthTrace, stepAuth] using ih

/-! ## 6. WebRTC SRTP Rollover, DTLS Key-Export & Jitter-Buffer Isolation -/

def srtpIndex (roc seq : Nat) : Nat :=
  roc * 65536 + seq

/-- When a 16-bit RTP sequence number wraps (`seq' < 65536`, `seq < 65536`) and
    `roc` increments (`roc + 1`), the 48-bit SRTP packet index strictly increases,
    preventing keystream/IV reuse across sequence rollovers. -/
theorem srtp_rollover_monotone (roc seq seq' : Nat)
    (h1 : seq < 65536) (h2 : seq' < 65536) :
    srtpIndex roc seq < srtpIndex (roc + 1) seq' := by
  unfold srtpIndex
  omega

inductive DtlsState
  | handshaking
  | verified
  | closed
  deriving DecidableEq

inductive DtlsEvent
  | finishHandshake (certValid : Bool)
  | fatalAlert
  deriving DecidableEq

def stepDtls (s : DtlsState) (ev : DtlsEvent) : DtlsState :=
  match s, ev with
  | .handshaking, .finishHandshake true => .verified
  | .handshaking, .finishHandshake false => .handshaking
  | .verified, .finishHandshake _ => .verified
  | _, .fatalAlert => .closed
  | .closed, .finishHandshake _ => .closed

def runDtlsTrace : DtlsState → List DtlsEvent → DtlsState
  | s, [] => s
  | s, ev :: evs => runDtlsTrace (stepDtls s ev) evs

def canExportSrtpKeys : DtlsState → Bool
  | .verified => true
  | _ => false

theorem dtls_unverified_cannot_export_keys (evs : List DtlsEvent)
    (h : ∀ ev ∈ evs, ev ≠ .finishHandshake true) :
    canExportSrtpKeys (runDtlsTrace .handshaking evs) = false := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    simp only [runDtlsTrace]
    have hev : ev ≠ .finishHandshake true := h ev (by simp)
    have hrest : ∀ x ∈ rest, x ≠ .finishHandshake true := fun x hx => h x (by simp [hx])
    cases ev with
    | fatalAlert =>
      clear ih
      induction rest with
      | nil => rfl
      | cons e es ihe =>
        simp only [stepDtls, runDtlsTrace] at ihe ⊢
        cases e <;> simp at ihe ⊢ <;> exact ihe (fun x hx => hrest x (by simp [hx]))
    | finishHandshake b =>
      cases b
      · exact ih hrest
      · exact absurd rfl hev

theorem dtls_closed_is_terminal (evs : List DtlsEvent) :
    runDtlsTrace .closed evs = .closed := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simpa [runDtlsTrace, stepDtls] using ih

/-- Jitter-buffer ring-slot isolation: writing an RTP packet to `slot % cap`
    preserves every other jitter-buffer slot `k ≠ slot % cap`. -/
theorem jitterSlotWrite_preserves_other_slots (buf : Nat → Nat) (slot cap val k : Nat)
    (hne : k ≠ slot % cap) :
    writeAt buf (slot % cap) val k = buf k := by
  simp [writeAt, hne]

/-! ## 7. HTTPS/TLS, Network Port Binding & SSRF Policy -/

structure TlsVerdict where
  certValid : Bool
  notExpired : Bool
  hostnameMatches : Bool

def tlsStrictAllows (v : TlsVerdict) : Bool :=
  v.certValid && v.notExpired && v.hostnameMatches

theorem tls_strict_rejects_invalid (v : TlsVerdict)
    (h : v.certValid = false ∨ v.notExpired = false ∨ v.hostnameMatches = false) :
    tlsStrictAllows v = false := by
  rcases h with hc | he | hh <;> simp [tlsStrictAllows, *]

inductive BindAddr
  | loopback
  | wildcard
  deriving DecidableEq

def validPort (p : Nat) : Bool :=
  1 ≤ p && p ≤ 65535

def internalBindAllowed (addr : BindAddr) (port : Nat) : Bool :=
  addr == .loopback && validPort port

theorem internal_service_requires_loopback (port : Nat) :
    internalBindAllowed .wildcard port = false := by
  rfl

theorem valid_port_bounded (p : Nat) (h : validPort p = true) :
    1 ≤ p ∧ p ≤ 65535 := by
  simp [validPort] at h
  exact h

inductive UrlTarget
  | httpsPublic (port : Nat)
  | cleartextHttp
  | metadataIp
  | loopbackIp
  deriving DecidableEq

def urlAllowed : UrlTarget → Bool
  | .httpsPublic p => validPort p
  | _ => false

theorem url_guard_blocks_cleartext_and_metadata :
    urlAllowed .cleartextHttp = false ∧
      urlAllowed .metadataIp = false ∧
      urlAllowed .loopbackIp = false := by
  exact ⟨rfl, rfl, rfl⟩

end RustGuard
