use crate::core::VerificationObligation;
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use std::path::PathBuf;

/// Pure-Rust SMT-LIB2 client (no C++ FFI/linking). Uses an external `z3` or
/// `cvc5` binary over stdin if installed on PATH (or Linux / macOS paths).
pub fn find_solver() -> Option<(PathBuf, &'static [&'static str])> {
    for (bin, args) in [
        ("z3", &["-smt2", "-in"][..]),
        ("/opt/homebrew/bin/z3", &["-smt2", "-in"][..]),
        ("/usr/local/bin/z3", &["-smt2", "-in"][..]),
        ("/usr/bin/z3", &["-smt2", "-in"][..]),
        ("/home/linuxbrew/.linuxbrew/bin/z3", &["-smt2", "-in"][..]),
        ("cvc5", &["--lang", "smt2"][..]),
        ("/opt/homebrew/bin/cvc5", &["--lang", "smt2"][..]),
        ("/usr/local/bin/cvc5", &["--lang", "smt2"][..]),
        ("/usr/bin/cvc5", &["--lang", "smt2"][..]),
        ("/home/linuxbrew/.linuxbrew/bin/cvc5", &["--lang", "smt2"][..]),
    ] {
        if Command::new(bin).arg("--version").output().is_ok_and(|o| o.status.success()) {
            return Some((PathBuf::from(bin), args));
        }
    }
    None
}

/// Attempts to prove an obligation by translating simple arithmetic/boolean
/// propositions to SMT-LIB2 and checking `unsat` of its negation.
pub fn try_prove(obligation: &VerificationObligation) -> Option<bool> {
    let (solver, args) = find_solver()?;
    let script = to_smtlib2(&obligation.proposition)?;
    let mut child = Command::new(solver)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    child.stdin.as_mut()?.write_all(script.as_bytes()).ok()?;
    let output = child.wait_with_output().ok()?;
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    Some(stdout.lines().any(|line| line.trim() == "unsat"))
}

pub fn to_smtlib2(proposition: &str) -> Option<String> {
    let tokens = tokenize(proposition)?;
    let mut parser = Parser { tokens: &tokens, pos: 0 };
    let expr = parser.parse_implies()?;
    if parser.pos != tokens.len() {
        return None;
    }
    let mut vars = BTreeSet::new();
    collect_vars(&expr, &mut vars);
    let mut out = String::from("(set-logic QF_LIA)\n");
    for var in vars {
        out.push_str(&format!("(declare-const {var} Int)\n"));
    }
    out.push_str(&format!("(assert (not {}))\n(check-sat)\n", expr.to_smt()));
    Some(out)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Ident(String),
    Int(i128),
    Op(String),
    LParen,
    RParen,
}

fn tokenize(input: &str) -> Option<Vec<Token>> {
    let chars: Vec<char> = input.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' {
            tokens.push(Token::LParen);
            i += 1;
            continue;
        }
        if c == ')' {
            tokens.push(Token::RParen);
            i += 1;
            continue;
        }
        if i + 1 < chars.len() {
            let two: String = [c, chars[i + 1]].iter().collect();
            if matches!(two.as_str(), "->" | "&&" | "||" | "/\\" | "\\/" | "<=" | ">=" | "==" | "!=") {
                tokens.push(Token::Op(two));
                i += 2;
                continue;
            }
        }
        if matches!(c, '+' | '-' | '*' | '<' | '>' | '=' | '!') {
            tokens.push(Token::Op(c.to_string()));
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let num: i128 = chars[start..i].iter().collect::<String>().parse().ok()?;
            tokens.push(Token::Int(num));
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            tokens.push(Token::Ident(chars[start..i].iter().collect()));
            continue;
        }
        return None;
    }
    Some(tokens)
}

enum Expr {
    Int(i128),
    Bool(bool),
    Var(String),
    Not(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
}

impl Expr {
    fn to_smt(&self) -> String {
        match self {
            Self::Int(v) => if *v < 0 { format!("(- {})", -v) } else { v.to_string() },
            Self::Bool(b) => if *b { "true".to_owned() } else { "false".to_owned() },
            Self::Var(name) => name.clone(),
            Self::Not(inner) => format!("(not {})", inner.to_smt()),
            Self::Bin(op, l, r) => format!("({op} {} {})", l.to_smt(), r.to_smt()),
        }
    }
}

fn collect_vars(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Var(name) => { out.insert(name.clone()); }
        Expr::Not(inner) => collect_vars(inner, out),
        Expr::Bin(_, l, r) => {
            collect_vars(l, out);
            collect_vars(r, out);
        }
        Expr::Int(_) | Expr::Bool(_) => {}
    }
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos)?.clone();
        self.pos += 1;
        Some(tok)
    }

    fn eat_op(&mut self, op: &str) -> bool {
        if matches!(self.peek(), Some(Token::Op(s)) if s == op) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_implies(&mut self) -> Option<Expr> {
        let left = self.parse_or()?;
        if self.eat_op("->") {
            let right = self.parse_implies()?;
            Some(Expr::Bin("=>", Box::new(left), Box::new(right)))
        } else {
            Some(left)
        }
    }

    fn parse_or(&mut self) -> Option<Expr> {
        let mut left = self.parse_and()?;
        while self.eat_op("||") || self.eat_op("\\/") {
            let right = self.parse_and()?;
            left = Expr::Bin("or", Box::new(left), Box::new(right));
        }
        Some(left)
    }

    fn parse_and(&mut self) -> Option<Expr> {
        let mut left = self.parse_cmp()?;
        while self.eat_op("&&") || self.eat_op("/\\") {
            let right = self.parse_cmp()?;
            left = Expr::Bin("and", Box::new(left), Box::new(right));
        }
        Some(left)
    }

    fn parse_cmp(&mut self) -> Option<Expr> {
        let left = self.parse_add()?;
        let op = match self.peek() {
            Some(Token::Op(s)) if matches!(s.as_str(), "==" | "=" | "!=" | "<" | "<=" | ">" | ">=") => s.clone(),
            _ => return Some(left),
        };
        self.pos += 1;
        let right = self.parse_add()?;
        Some(match op.as_str() {
            "==" | "=" => Expr::Bin("=", Box::new(left), Box::new(right)),
            "!=" => Expr::Not(Box::new(Expr::Bin("=", Box::new(left), Box::new(right)))),
            "<" => Expr::Bin("<", Box::new(left), Box::new(right)),
            "<=" => Expr::Bin("<=", Box::new(left), Box::new(right)),
            ">" => Expr::Bin(">", Box::new(left), Box::new(right)),
            ">=" => Expr::Bin(">=", Box::new(left), Box::new(right)),
            _ => return None,
        })
    }

    fn parse_add(&mut self) -> Option<Expr> {
        let mut left = self.parse_mul()?;
        loop {
            if self.eat_op("+") {
                let right = self.parse_mul()?;
                left = Expr::Bin("+", Box::new(left), Box::new(right));
            } else if self.eat_op("-") {
                let right = self.parse_mul()?;
                left = Expr::Bin("-", Box::new(left), Box::new(right));
            } else {
                break;
            }
        }
        Some(left)
    }

    fn parse_mul(&mut self) -> Option<Expr> {
        let mut left = self.parse_unary()?;
        while self.eat_op("*") {
            let right = self.parse_unary()?;
            left = Expr::Bin("*", Box::new(left), Box::new(right));
        }
        Some(left)
    }

    fn parse_unary(&mut self) -> Option<Expr> {
        if self.eat_op("!") {
            return Some(Expr::Not(Box::new(self.parse_unary()?)));
        }
        if self.eat_op("-") {
            return Some(Expr::Bin("-", Box::new(Expr::Int(0)), Box::new(self.parse_unary()?)));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Option<Expr> {
        match self.next()? {
            Token::LParen => {
                let inner = self.parse_implies()?;
                if !matches!(self.next(), Some(Token::RParen)) {
                    return None;
                }
                Some(inner)
            }
            Token::Int(v) => Some(Expr::Int(v)),
            Token::Ident(name) => match name.as_str() {
                "True" | "true" => Some(Expr::Bool(true)),
                "False" | "false" => Some(Expr::Bool(false)),
                _ => Some(Expr::Var(name)),
            },
            Token::Op(_) | Token::RParen => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::to_smtlib2;

    #[test]
    fn translates_implication_and_inequality_to_smtlib2() {
        let smt = to_smtlib2("(x > 0) -> (x != 0)").expect("should parse");
        assert!(smt.contains("(declare-const x Int)"));
        assert!(smt.contains("(assert (not (=> (> x 0) (not (= x 0)))))"));
    }

    #[test]
    fn rejects_unsupported_lean_syntax_gracefully() {
        assert!(to_smtlib2("function_correct(foo)").is_none());
    }
}
