//! Turns unchecked boundaries into edge-case tests for their enclosing functions.
use crate::core::{AnalysisIssue, TempTestResult, TempTestStatus};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use syn::spanned::Spanned;
use syn::{Attribute, Expr, FnArg, ImplItem, Item, Pat, ReturnType, Safety, Signature, Type};

/// Upper bound on the calls made by one generated test.
const MAX_CASES: usize = 64;

/// Names that reach outside the process. A function that may touch one of these
/// is never called with made-up inputs.
const EFFECTS: &[&str] = &[
    "Command", "File", "OpenOptions", "fs", "remove_file", "remove_dir", "remove_dir_all", "create_dir",
    "create_dir_all", "TcpStream", "TcpListener", "UdpSocket", "UnixStream", "UnixListener", "setuid", "setgid",
    "seteuid", "setegid", "chroot", "prctl", "ioperm", "iopl", "fork", "execve", "execvp", "kill", "exit", "abort",
    "asm", "global_asm", "naked_asm", "libc", "nix", "winapi", "windows_sys", "set_var", "remove_var", "mmap",
    "munmap", "stdin",
];

/// A generated test and where it has to be inserted in the copied source file.
#[derive(Debug, Clone)]
pub struct PlannedTest {
    pub file: PathBuf,
    pub module: String,
    pub code: String,
    /// Byte offset of the insertion point, or `None` for the end of the file.
    pub offset: Option<usize>,
    pub cases: usize,
    pub function: String,
    pub boundaries: Vec<String>,
}

impl PlannedTest {
    pub fn result(&self, status: TempTestStatus, detail: impl Into<String>) -> TempTestResult {
        TempTestResult {
            function: Some(self.function.clone()),
            boundaries: self.boundaries.clone(),
            status,
            cases: self.cases,
            detail: detail.into(),
            input: None,
        }
    }
}

#[derive(Debug, Default)]
pub struct Plan {
    pub tests: Vec<PlannedTest>,
    pub skipped: Vec<TempTestResult>,
}

struct Function {
    sig: Signature,
    /// `None` for free functions, otherwise the `impl` target type.
    self_ty: Option<Type>,
    generic_impl: bool,
    cfgs: Vec<String>,
    lines: (usize, usize),
    insert_at: Option<usize>,
    body: String,
    requires: Vec<String>,
}

#[derive(Default)]
struct SourceFile {
    functions: Vec<Function>,
    /// Types with `Default`, derived or implemented by hand.
    defaults: BTreeSet<String>,
    /// Types declared in this file.
    declared: BTreeSet<String>,
    foreign: BTreeSet<String>,
}

/// Plans one test per function that contains an unchecked boundary. `files` is
/// every analyzed source file, so side effects can be followed across files.
pub fn plan(files: &[PathBuf], boundaries: &[&AnalysisIssue]) -> Plan {
    let mut sources = BTreeMap::new();
    for path in files {
        if let Ok(text) = std::fs::read_to_string(path)
            && let Some(parsed) = parse(&text)
        {
            sources.insert(path.clone(), parsed);
        }
    }
    plan_sources(&sources, boundaries)
}

fn plan_sources(sources: &BTreeMap<PathBuf, SourceFile>, boundaries: &[&AnalysisIssue]) -> Plan {
    let effects = effectful_functions(sources);
    let mut plan = Plan::default();
    let mut by_function: BTreeMap<(&PathBuf, usize), Vec<String>> = BTreeMap::new();
    let mut skipped: BTreeMap<(Option<String>, String), Vec<String>> = BTreeMap::new();
    for issue in boundaries {
        let label = format!("{} [{}]", issue.id, issue.category);
        if issue.category == "lean_proof_hole" {
            skipped.entry((None, "Lean proof hole; there is no Rust code to run".to_owned())).or_default().push(label);
            continue;
        }
        let located = sources
            .iter()
            .find(|(path, _)| issue.id == format!("{}:{}", path.display(), issue.line))
            .and_then(|(path, source)| {
                let index = source.functions.iter().position(|f| f.lines.0 <= issue.line && issue.line <= f.lines.1)?;
                Some((path, index))
            });
        let entry = match located {
            Some(key) => by_function.entry(key).or_default(),
            None => skipped.entry((None, "not inside a function that can be called".to_owned())).or_default(),
        };
        // One line can raise the same boundary several times.
        if !entry.contains(&label) {
            entry.push(label);
        }
    }
    for ((path, index), labels) in by_function {
        let source = &sources[path];
        let function = &source.functions[index];
        match build(function, source, &effects) {
            Ok((body, cases)) => {
                let module = format!("__lean_verify_{}", plan.tests.len());
                plan.tests.push(PlannedTest {
                    file: path.clone(),
                    code: render(&module, &function.cfgs, &body),
                    module,
                    offset: function.insert_at,
                    cases,
                    function: function.name(),
                    boundaries: labels,
                });
            }
            Err(reason) => skipped.entry((Some(function.name()), reason)).or_default().extend(labels),
        }
    }
    plan.skipped = skipped
        .into_iter()
        .map(|((function, detail), boundaries)| TempTestResult {
            function,
            boundaries,
            status: TempTestStatus::Skipped,
            cases: 0,
            detail,
            input: None,
        })
        .collect();
    plan
}

impl Function {
    fn name(&self) -> String {
        match &self.self_ty {
            Some(ty) => format!("{}::{}", compact(ty), self.sig.ident),
            None => self.sig.ident.to_string(),
        }
    }

    fn type_name(&self) -> Option<String> {
        self.self_ty.as_ref().and_then(type_ident)
    }
}

fn parse(text: &str) -> Option<SourceFile> {
    let file = syn::parse_file(text).ok()?;
    let mut out = SourceFile::default();
    collect(&file.items, text, None, &[], &mut out);
    Some(out)
}

fn collect(items: &[Item], text: &str, insert_at: Option<usize>, cfgs: &[String], out: &mut SourceFile) {
    for item in items {
        match item {
            Item::Fn(f) if !is_test_only(&f.attrs) => out.functions.push(Function {
                sig: f.sig.clone(),
                self_ty: None,
                generic_impl: false,
                cfgs: with_cfgs(cfgs, &f.attrs),
                lines: (f.sig.span().start().line, f.block.span().end().line),
                insert_at,
                body: f.block.to_token_stream().to_string(),
                requires: requires_above(text, f.sig.fn_token.span.start().line),
            }),
            Item::Impl(imp) if !is_test_only(&imp.attrs) => {
                if let Some((path, _)) = &imp.trait_
                    && path.segments.last().is_some_and(|s| s.ident == "Default")
                {
                    out.defaults.extend(type_ident(&imp.self_ty));
                }
                let impl_cfgs = with_cfgs(cfgs, &imp.attrs);
                for member in &imp.items {
                    if let ImplItem::Fn(f) = member
                        && !is_test_only(&f.attrs)
                    {
                        out.functions.push(Function {
                            sig: f.sig.clone(),
                            self_ty: Some((*imp.self_ty).clone()),
                            generic_impl: has_type_params(&imp.generics),
                            cfgs: with_cfgs(&impl_cfgs, &f.attrs),
                            lines: (f.sig.span().start().line, f.block.span().end().line),
                            insert_at,
                            body: f.block.to_token_stream().to_string(),
                            requires: requires_above(text, f.sig.fn_token.span.start().line),
                        });
                    }
                }
            }
            Item::Mod(m) if !is_test_only(&m.attrs) => {
                if let Some((brace, inner)) = &m.content {
                    let close = brace.span.close().start();
                    let offset = byte_offset(text, close.line, close.column);
                    collect(inner, text, offset, cfgs, out);
                }
            }
            Item::Struct(s) => declare(&s.ident, &s.attrs, out),
            Item::Enum(e) => declare(&e.ident, &e.attrs, out),
            Item::Union(u) => declare(&u.ident, &u.attrs, out),
            Item::ForeignMod(block) => {
                for foreign in &block.items {
                    if let syn::ForeignItem::Fn(f) = foreign {
                        out.foreign.insert(f.sig.ident.to_string());
                    }
                }
            }
            _ => {}
        }
    }
}

fn declare(ident: &syn::Ident, attrs: &[Attribute], out: &mut SourceFile) {
    out.declared.insert(ident.to_string());
    let derives_default = attrs
        .iter()
        .filter(|a| a.path().is_ident("derive"))
        .any(|a| idents(&a.to_token_stream().to_string()).any(|word| word == "Default"));
    if derives_default {
        out.defaults.insert(ident.to_string());
    }
}

fn with_cfgs(outer: &[String], attrs: &[Attribute]) -> Vec<String> {
    let own = attrs.iter().filter(|a| a.path().is_ident("cfg")).map(|a| a.to_token_stream().to_string());
    outer.iter().cloned().chain(own).collect()
}

fn is_test_only(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test") || (a.path().is_ident("cfg") && compact(a) == "#[cfg(test)]")
    })
}

fn has_type_params(generics: &syn::Generics) -> bool {
    generics.type_params().next().is_some() || generics.const_params().next().is_some()
}

fn compact(tokens: &impl ToTokens) -> String {
    tokens.to_token_stream().to_string().replace(' ', "")
}

/// Splits source text into identifier-like words.
fn idents(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|word| !word.is_empty())
}

/// `proc_macro2` columns count characters, so convert to a byte offset.
fn byte_offset(text: &str, line: usize, column: usize) -> Option<usize> {
    let bom = if text.starts_with('\u{feff}') { '\u{feff}'.len_utf8() } else { 0 };
    let text = &text[bom..];
    let start: usize = text.split_inclusive('\n').take(line.checked_sub(1)?).map(str::len).sum();
    let within: usize = text.get(start..)?.chars().take(column).map(char::len_utf8).sum();
    Some(bom + start + within)
}

/// Collects `// @requires` lines from the comments and attributes directly above a function.
fn requires_above(text: &str, fn_line: usize) -> Vec<String> {
    let lines: Vec<&str> = text.lines().take(fn_line.saturating_sub(1)).collect();
    let mut found: Vec<String> = lines
        .iter()
        .rev()
        .map(|line| line.trim())
        .take_while(|line| line.is_empty() || line.starts_with("//") || line.starts_with("#["))
        .filter_map(|line| line.strip_prefix("// @requires ").map(|value| value.trim().to_owned()))
        .collect();
    found.reverse();
    found
}

/// The identifier of a type, looking through references.
fn type_ident(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        Type::Reference(r) => type_ident(&r.elem),
        _ => None,
    }
}

/// Maps every function that may reach an [`EFFECTS`] name, directly or through
/// other functions in the workspace, to the name that makes it unsafe to run.
fn effectful_functions(sources: &BTreeMap<PathBuf, SourceFile>) -> BTreeMap<String, String> {
    let mut effects: BTreeMap<String, String> = BTreeMap::new();
    for source in sources.values() {
        for name in &source.foreign {
            effects.insert(name.clone(), format!("extern {name}"));
        }
    }
    loop {
        let mut changed = false;
        for function in sources.values().flat_map(|s| &s.functions) {
            if let Some(cause) = effect_in(&function.body, function.type_name().as_deref(), &effects) {
                for key in effect_keys(function) {
                    changed |= effects.insert(key, cause.clone()).is_none();
                }
            }
        }
        if !changed {
            return effects;
        }
    }
}

fn effect_keys(function: &Function) -> Vec<String> {
    let name = function.sig.ident.to_string();
    match function.type_name() {
        Some(ty) if function.sig.receiver().is_some() => vec![format!("{ty}::{name}"), format!(".{name}")],
        Some(ty) => vec![format!("{ty}::{name}")],
        None => vec![name],
    }
}

/// `body` is a token stream rendered by `proc_macro2`, so tokens are space separated
/// closely enough to tell `.name`, `Type :: name` and plain `name` apart.
fn effect_in(body: &str, self_ty: Option<&str>, effects: &BTreeMap<String, String>) -> Option<String> {
    let mut previous: Option<&str> = None;
    let mut before = "";
    let mut rest = body;
    while let Some(start) = rest.find(|c: char| c.is_alphabetic() || c == '_') {
        let separator = rest[..start].trim();
        // String contents are rendered inline; skip over literals.
        if let Some(quote) = rest[..start].find('"') {
            rest = skip_string(&rest[quote + 1..]);
            previous = None;
            before = "";
            continue;
        }
        let tail = &rest[start..];
        let end = tail.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(tail.len());
        let word = &tail[..end];
        let joined = if separator.is_empty() { before } else { separator };
        if joined.ends_with('.') && !joined.ends_with("..") {
            if let Some(cause) = effects.get(&format!(".{word}")) {
                return Some(cause.clone());
            }
        } else {
            if EFFECTS.contains(&word) {
                return Some(word.to_owned());
            }
            let owner = previous.filter(|p| joined == "::" && p.starts_with(char::is_uppercase));
            let key = match owner {
                Some("Self") => format!("{}::{word}", self_ty.unwrap_or("Self")),
                Some(owner) => format!("{owner}::{word}"),
                None => word.to_owned(),
            };
            if let Some(cause) = effects.get(&key) {
                return Some(cause.clone());
            }
        }
        previous = Some(word);
        before = "";
        rest = &tail[end..];
    }
    None
}

fn skip_string(text: &str) -> &str {
    let mut escaped = false;
    for (index, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return &text[index + 1..],
            _ => {}
        }
    }
    ""
}

/// Input generation for one function.
struct Inputs<'a> {
    source: &'a SourceFile,
    effects: &'a BTreeMap<String, String>,
    self_ty: Option<&'a Type>,
    /// Keep integers small, because the body allocates based on them.
    small: bool,
}

fn build(
    function: &Function,
    source: &SourceFile,
    effects: &BTreeMap<String, String>,
) -> Result<(String, usize), String> {
    let sig = &function.sig;
    if let Some(cause) = effect_in(&function.body, function.type_name().as_deref(), effects) {
        return Err(format!("may affect the system outside the test (`{cause}`), so it was not run"));
    }
    if sig.asyncness.is_some() {
        return Err("async function; needs an executor".to_owned());
    }
    if function.generic_impl || has_type_params(&sig.generics) {
        return Err("generic function; needs a concrete type".to_owned());
    }
    let is_unsafe = matches!(sig.safety, Safety::Unsafe(_));
    if is_unsafe && function.requires.is_empty() {
        return Err("`unsafe fn` without `// @requires`; any input could break its safety contract".to_owned());
    }
    let mut conditions = Vec::new();
    for requirement in &function.requires {
        match syn::parse_str::<Expr>(requirement) {
            Ok(expr) if !matches!(expr, Expr::Assign(_)) && !idents(requirement).any(|w| w == "self") => {
                conditions.push(format!("({requirement})"));
            }
            _ => return Err(format!("`@requires {requirement}` is not a Rust condition on the arguments")),
        }
    }

    let inputs = Inputs {
        source,
        effects,
        self_ty: function.self_ty.as_ref(),
        small: idents(&function.body).any(|w| {
            matches!(w, "with_capacity" | "vec" | "reserve" | "reserve_exact" | "resize" | "repeat" | "alloc" | "alloc_zeroed" | "from_size_align" | "array")
        }),
    };
    let mut names = Vec::new();
    let mut choices = Vec::new();
    for (index, arg) in sig.inputs.iter().enumerate() {
        let (name, ty) = match arg {
            FnArg::Receiver(_) => ("__lv_self".to_owned(), function.self_ty.as_ref().ok_or("unsupported receiver")?),
            FnArg::Typed(typed) => {
                let name = match &*typed.pat {
                    Pat::Ident(ident) => ident.ident.to_string(),
                    _ => format!("__lv_arg{index}"),
                };
                (name, &*typed.ty)
            }
        };
        choices.push(inputs.values(ty, 0)?);
        names.push(name);
    }

    let has_self = sig.receiver().is_some();
    let arguments = names.iter().skip(usize::from(has_self)).cloned().collect::<Vec<_>>().join(", ");
    let target = match (&function.self_ty, has_self) {
        (_, true) => format!("__lv_self.{}", sig.ident),
        (Some(ty), false) => format!("<{}>::{}", ty.to_token_stream(), sig.ident),
        (None, false) => format!("super::{}", sig.ident),
    };
    let mut call = format!("{target}({arguments})");
    if is_unsafe {
        call = format!("unsafe {{ {call} }}");
    }

    let picks = combinations(&choices.iter().map(Vec::len).collect::<Vec<_>>());
    let mut body = String::new();
    for pick in &picks {
        let values: Vec<&String> = pick.iter().zip(&choices).map(|(&i, options)| &options[i]).collect();
        let label = names.iter().zip(&values).map(|(n, v)| format!("{} = {}", n.trim_start_matches("__lv_"), pretty(v))).collect::<Vec<_>>().join(", ");
        let bindings = names.iter().zip(&values).map(|(n, v)| format!("let mut {n} = {v}; ")).collect::<String>();
        let guard = if conditions.is_empty() {
            String::new()
        } else {
            format!("if !({}) {{ return false; }} ", conditions.join(" && "))
        };
        body.push_str(&format!("        __lv_case({label:?}, || {{ {bindings}{guard}let _ = {call}; true }});\n"));
    }
    Ok((body, picks.len()))
}

/// Drops the helper paths that only exist to survive shadowing and `no_std`.
fn pretty(value: &str) -> String {
    value.replace("__lv_std::vec::Vec::", "Vec::").replace("__lv_std::string::String::", "String::").replace("__lv_std::boxed::Box::", "Box::").replace("__lv_std::default::Default::", "Default::")
}

impl Inputs<'_> {
    /// Edge-case expressions for a type, mildest first.
    fn values(&self, ty: &Type, depth: usize) -> Result<Vec<String>, String> {
        if depth > 4 {
            return Err("argument type is nested too deeply".to_owned());
        }
        match ty {
            Type::Paren(p) => self.values(&p.elem, depth),
            Type::Group(g) => self.values(&g.elem, depth),
            Type::Reference(r) => {
                let and = if r.mutability.is_some() { "&mut " } else { "&" };
                match &*r.elem {
                    Type::Slice(s) => Ok(self.lists(&s.elem, depth)?.into_iter().map(|l| format!("{and}[{l}][..]")).collect()),
                    Type::Path(p) if p.path.is_ident("str") && r.mutability.is_none() => Ok(strings()),
                    Type::TraitObject(_) => Err("takes a trait object".to_owned()),
                    inner => Ok(self.values(inner, depth + 1)?.into_iter().map(|v| format!("{and}{v}")).collect()),
                }
            }
            Type::Tuple(t) => {
                let parts = t.elems.iter().map(|e| self.values(e, depth + 1)).collect::<Result<Vec<_>, _>>()?;
                let longest = parts.iter().map(Vec::len).max().unwrap_or(1);
                Ok((0..longest)
                    .map(|i| format!("({})", parts.iter().map(|p| format!("{}, ", p[i % p.len()])).collect::<String>()))
                    .collect())
            }
            Type::Array(a) => {
                let Ok(len) = compact(&a.len).trim_end_matches("usize").parse::<usize>() else {
                    return Err("array length is not a literal".to_owned());
                };
                if len > 1024 {
                    return Err("array argument is too large".to_owned());
                }
                let elems = self.values(&a.elem, depth + 1)?;
                Ok(elems.iter().take(3).map(|e| format!("[{}]", vec![e.as_str(); len].join(", "))).collect())
            }
            Type::Ptr(_) => Err("takes a raw pointer; no valid pointer can be made up".to_owned()),
            Type::ImplTrait(_) => Err("takes an `impl Trait` argument".to_owned()),
            Type::Path(p) if p.qself.is_none() => self.path_values(p, depth),
            _ => Err(format!("no inputs known for type `{}`", compact(ty))),
        }
    }

    fn path_values(&self, ty: &syn::TypePath, depth: usize) -> Result<Vec<String>, String> {
        let segment = ty.path.segments.last().ok_or("empty type path")?;
        let name = segment.ident.to_string();
        let inner = || match &segment.arguments {
            syn::PathArguments::AngleBracketed(args) => args.args.iter().find_map(|a| match a {
                syn::GenericArgument::Type(t) => Some(t),
                _ => None,
            }),
            _ => None,
        };
        let owned = |values: &[&str]| values.iter().map(|v| (*v).to_owned()).collect::<Vec<_>>();
        Ok(match name.as_str() {
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => {
                let mut values: Vec<String> = [0, 1, 2, 3, 4, 7, 64].iter().map(|n| format!("{n}{name}")).collect();
                if !self.small {
                    values.push(format!("{name}::MAX"));
                }
                values
            }
            "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => {
                let mut values: Vec<String> = ["0", "1", "-1", "3", "64"].iter().map(|n| format!("{n}{name}")).collect();
                if !self.small {
                    values.extend([format!("{name}::MIN"), format!("{name}::MAX")]);
                }
                values
            }
            "f32" | "f64" => {
                let mut values: Vec<String> = ["0.0", "1.0", "-1.0"].iter().map(|n| format!("{n}{name}")).collect();
                values.extend(["MAX", "INFINITY", "NAN"].iter().map(|c| format!("{name}::{c}")));
                values
            }
            "bool" => owned(&["false", "true"]),
            "char" => owned(&["'a'", "'\\0'", "'\\u{10FFFF}'"]),
            "String" => strings().into_iter().map(|s| format!("__lv_std::string::String::from({s})")).collect(),
            "Vec" => {
                let elem = inner().ok_or("`Vec` without an element type")?;
                self.lists(elem, depth)?.into_iter().map(|l| format!("__lv_std::vec::Vec::from([{l}])")).collect()
            }
            "Box" => match inner().ok_or("`Box` without an inner type")? {
                Type::Slice(_) | Type::TraitObject(_) => return Err("takes a boxed unsized value".to_owned()),
                t => self.values(t, depth + 1)?.into_iter().map(|v| format!("__lv_std::boxed::Box::new({v})")).collect(),
            },
            "Option" => {
                let t = inner().ok_or("`Option` without an inner type")?;
                let mut values = owned(&["None"]);
                values.extend(self.values(t, depth + 1)?.into_iter().map(|v| format!("Some({v})")));
                values
            }
            "Self" => match self.self_ty {
                Some(ty) if type_ident(ty).as_deref() != Some("Self") => return self.values(ty, depth + 1),
                _ => return Err("`Self` outside an impl".to_owned()),
            },
            _ => self.constructed(&name, ty, depth)?,
        })
    }

    /// Values of a user type: `Default` first, then a plain `new(...)`.
    fn constructed(&self, name: &str, ty: &syn::TypePath, depth: usize) -> Result<Vec<String>, String> {
        let mut values = Vec::new();
        let path = ty.to_token_stream().to_string();
        if self.source.defaults.contains(name) || !self.source.declared.contains(name) {
            values.push(format!("<{path} as __lv_std::default::Default>::default()"));
        }
        let constructor = self.source.functions.iter().find(|f| {
            f.sig.ident == "new"
                && f.type_name().as_deref() == Some(name)
                && !f.generic_impl
                && !has_type_params(&f.sig.generics)
                && f.sig.receiver().is_none()
                && !matches!(f.sig.safety, Safety::Unsafe(_))
                && f.requires.is_empty()
                && matches!(&f.sig.output, ReturnType::Type(_, out) if type_ident(out).is_some_and(|o| o == "Self" || o == name))
        });
        if let Some(new) = constructor
            && !self.effects.contains_key(&format!("{name}::new"))
        {
            let args = new
                .sig
                .inputs
                .iter()
                .filter_map(|a| if let FnArg::Typed(t) = a { Some(&t.ty) } else { None })
                // Constructors often size a buffer, so never pass them a huge number.
                .map(|t| Inputs { small: true, ..*self }.values(t, depth + 1))
                .collect::<Result<Vec<_>, _>>();
            if let Ok(args) = args {
                let variants = args.iter().map(Vec::len).max().unwrap_or(1).min(4);
                // Skip the first value (zero/empty) where there is another one:
                // constructors commonly reject it, which would hide the method under test.
                for i in 0..variants {
                    let picked: Vec<&str> = args.iter().map(|a| a[(i + 1) % a.len()].as_str()).collect();
                    values.push(format!("<{path}>::new({})", picked.join(", ")));
                }
            }
        }
        if values.is_empty() {
            return Err(format!("cannot build a `{name}`: it has no `Default` and no plain `new(...)`"));
        }
        values.dedup();
        Ok(values)
    }

    /// Comma-separated element lists: empty, one, three and eight elements.
    fn lists(&self, elem: &Type, depth: usize) -> Result<Vec<String>, String> {
        let elems = self.values(elem, depth + 1)?;
        Ok([0usize, 1, 3, 8]
            .iter()
            .map(|&len| (0..len).map(|i| elems[i % elems.len()].as_str()).collect::<Vec<_>>().join(", "))
            .collect())
    }
}

fn strings() -> Vec<String> {
    ["\"\"", "\"a\"", "\"h\\u{e9}llo\\0\"", "\"0123456789abcdef\""].iter().map(|s| (*s).to_owned()).collect()
}

/// Picks one option per argument. Every combination is used when they fit in
/// [`MAX_CASES`]; otherwise each argument is varied alone and the remaining
/// room is spread evenly over the full product.
fn combinations(sizes: &[usize]) -> Vec<Vec<usize>> {
    let decode = |mut n: usize| -> Vec<usize> {
        sizes
            .iter()
            .map(|&size| {
                let digit = n % size;
                n /= size;
                digit
            })
            .collect()
    };
    let total = sizes.iter().fold(1usize, |acc, &size| acc.saturating_mul(size));
    if total <= MAX_CASES {
        return (0..total).map(decode).collect();
    }
    let mut picks = vec![vec![0; sizes.len()]];
    for (arg, &size) in sizes.iter().enumerate() {
        for option in 1..size {
            let mut pick = vec![0; sizes.len()];
            pick[arg] = option;
            picks.push(pick);
        }
    }
    picks.truncate(MAX_CASES / 2);
    let room = MAX_CASES - picks.len();
    // An odd step close to total/room reaches different values of every argument.
    let step = (total / room) | 1;
    let mut seen: BTreeSet<Vec<usize>> = picks.iter().cloned().collect();
    for i in 1..=room {
        let pick = decode((total - 1).saturating_sub((i - 1) * step));
        if seen.insert(pick.clone()) {
            picks.push(pick);
        }
    }
    picks
}

fn render(module: &str, cfgs: &[String], body: &str) -> String {
    let cfgs = cfgs.iter().map(|c| format!("{c}\n")).collect::<String>();
    format!(
        r#"
#[cfg(test)]
{cfgs}#[allow(unused, deprecated)]
mod {module} {{
    extern crate std as __lv_std;
    use super::*;

    fn __lv_case(input: &str, call: impl FnOnce() -> bool) {{
        __lv_std::eprintln!("@@lv-start {{input}}");
        match __lv_std::panic::catch_unwind(__lv_std::panic::AssertUnwindSafe(call)) {{
            Ok(true) => __lv_std::eprintln!("@@lv-ok"),
            Ok(false) => __lv_std::eprintln!("@@lv-excluded"),
            Err(_) => __lv_std::eprintln!("@@lv-panic"),
        }}
    }}

    #[test]
    fn __lv_probe() {{
{body}        __lv_std::eprintln!("@@lv-done");
    }}
}}
// end {module}
"#
    )
}

/// Inserts tests into the text of the file they belong to.
pub(super) fn insert(original: &str, tests: &[&PlannedTest]) -> String {
    let mut ordered: Vec<&&PlannedTest> = tests.iter().collect();
    ordered.sort_by_key(|t| std::cmp::Reverse(t.offset.unwrap_or(original.len())));
    let mut text = original.to_owned();
    for test in ordered {
        text.insert_str(test.offset.unwrap_or(original.len()), &test.code);
    }
    text
}

/// 1-based line range a test occupies in the instrumented text.
pub(super) fn line_range(text: &str, module: &str) -> Option<(usize, usize)> {
    let open = format!("mod {module} {{");
    let close = format!("// end {module}");
    let start = text.lines().position(|l| l == open)?;
    let end = text.lines().position(|l| l == close)?;
    Some((start + 1, end + 1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn plan_for(source: &str) -> Plan {
        let path = Path::new("src/lib.rs");
        let analysis = crate::mir::analyze_source(path, source);
        let boundaries: Vec<&AnalysisIssue> = analysis.issues.iter().filter(|i| i.is_unchecked_boundary()).collect();
        assert!(!boundaries.is_empty(), "analyzer reported no boundary");
        let sources = BTreeMap::from([(path.to_path_buf(), parse(source).expect("valid Rust"))]);
        plan_sources(&sources, &boundaries)
    }

    fn skip_reason(source: &str) -> String {
        let plan = plan_for(source);
        assert!(plan.tests.is_empty(), "unexpected test: {:?}", plan.tests);
        plan.skipped[0].detail.clone()
    }

    #[test]
    fn plans_one_test_per_function_with_edge_cases() {
        let plan = plan_for("pub fn get(v: &[u8], i: usize) -> u8 {\n    let x = unsafe { *v.get_unchecked(i) };\n    let y = unsafe { *v.get_unchecked(0) };\n    x ^ y\n}\n");
        assert_eq!(plan.tests.len(), 1);
        let test = &plan.tests[0];
        assert_eq!(test.function, "get");
        assert!(test.boundaries.len() >= 2);
        assert!(test.cases <= MAX_CASES);
        assert!(test.code.contains("super::get(v, i)"));
        assert!(test.code.contains("usize::MAX"));
        syn::parse_file(&test.code).expect("generated code parses");
    }

    #[test]
    fn requires_filters_inputs_and_allows_unsafe_fn() {
        let body = "pub unsafe fn at(v: &[u8], i: usize) -> u8 {\n    unsafe { *v.get_unchecked(i) }\n}\n";
        assert!(skip_reason(body).contains("without `// @requires`"));
        let plan = plan_for(&format!("// @requires i < v.len()\n{body}"));
        assert!(plan.tests[0].code.contains("if !((i < v.len())) { return false; }"));
        assert!(skip_reason(&format!("// @requires i = 0\n{body}")).contains("not a Rust condition"));
    }

    #[test]
    fn never_runs_functions_with_side_effects() {
        let indirect = "fn wipe(p: &str) { std::fs::remove_dir_all(p).ok(); }\nstruct S;\nimpl S { fn go(&self) { wipe(\"/\"); } }\npub fn f(s: &str) {\n    S.go();\n    unsafe { s.as_bytes().get_unchecked(0); }\n}\n";
        assert!(skip_reason(indirect).contains("outside the test"));
        let ffi = "unsafe extern \"C\" { fn launch(n: i32); }\npub fn f(n: i32) {\n    unsafe { launch(n) }\n}\n";
        let plan = plan_for(ffi);
        assert!(plan.tests.is_empty());
        assert!(plan.skipped.iter().any(|s| s.detail.contains("extern launch")));
    }

    #[test]
    fn words_in_strings_are_not_side_effects() {
        let plan = plan_for("pub fn f(v: &[u8]) -> u8 {\n    let _m = \"exit the \\\" fs Command\";\n    unsafe { *v.get_unchecked(0) }\n}\n");
        assert_eq!(plan.tests.len(), 1);
    }

    #[test]
    fn explains_untestable_boundaries() {
        assert!(skip_reason("pub fn f(p: *const u8) -> u8 {\n    unsafe { *p }\n}\n").contains("raw pointer"));
        assert!(skip_reason("pub fn f<T>(v: &[T]) -> &T {\n    unsafe { v.get_unchecked(0) }\n}\n").contains("generic"));
        assert!(skip_reason("pub struct S(u8);\nunsafe impl Send for S {}\n").contains("not inside a function"));
        assert!(skip_reason("pub struct S(u8);\nimpl S {\n    pub fn f(&self) -> u8 {\n        unsafe { *[self.0].get_unchecked(0) }\n    }\n}\n").contains("cannot build a `S`"));
    }

    #[test]
    fn builds_receivers_and_inserts_into_inline_modules() {
        let source = "mod é {\n    pub struct Buf(Vec<u8>);\n    impl Buf {\n        pub fn new(n: usize) -> Self { Buf(vec![0; n]) }\n        fn at(&self, i: usize) -> u8 {\n            unsafe { *self.0.get_unchecked(i) }\n        }\n    }\n}\n";
        let plan = plan_for(source);
        let test = &plan.tests[0];
        assert_eq!(test.function, "Buf::at");
        assert!(test.code.contains("<Buf>::new(1usize)"));
        assert!(!test.code.contains("::new(usize::MAX)"));
        let text = insert(source, &[test]);
        let file = syn::parse_file(&text).expect("instrumented file parses");
        assert_eq!(file.items.len(), 1, "test must land inside the module");
        assert!(line_range(&text, &test.module).is_some());
    }

    #[test]
    fn combinations_are_bounded_unique_and_cover_every_option() {
        for sizes in [vec![], vec![3], vec![4, 8], vec![8, 8, 8], vec![7, 6, 4, 8, 2]] {
            let picks = combinations(&sizes);
            assert!(!picks.is_empty() && picks.len() <= MAX_CASES);
            assert_eq!(picks.iter().collect::<BTreeSet<_>>().len(), picks.len());
            for (arg, &size) in sizes.iter().enumerate() {
                assert_eq!(picks.iter().map(|p| p[arg]).collect::<BTreeSet<_>>().len(), size);
            }
        }
    }
}
