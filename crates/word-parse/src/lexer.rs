use crate::ParseIssue;
use std::borrow::Cow;
use word_ast::{ByteRange, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Import,
    Pub,
    Use,
    Const,
    Struct,
    Enum,
    Match,
    Break,
    Continue,
    Fn,
    Type,
    Resource,
    Req,
    Ens,
    Inv,
    Dec,
    Eff,
    Own,
    View,
    Let,
    If,
    Else,
    While,
    For,
    In,
    Ret,
    New,
    Transition,
    Consume,
    True,
    False,
    I64,
    Bool,

    // Identifiers & Literals
    Ident(String),
    Int(i64),
    Float(u64),
    IntMinMag,
    WideMagnitude(u64),
    Str(String),
    Format(String),

    // Punctuation & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonColon, // ::
    Semi,
    Dot,
    DotDot,   // ..
    DotDotEq, // ..=
    At,
    Arrow,    // ->
    FatArrow, // =>
    Iff,      // <=>
    Question, // ?
    Plus,
    WrapAdd,
    WrapSub,
    WrapMul,
    WrapAddEq,
    WrapSubEq,
    WrapMulEq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
    Eq,
    EqEq,
    Bang,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,

    Eof,
}

impl std::fmt::Display for TokenKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let spelling = match self {
            Self::Import => "import",
            Self::Pub => "pub",
            Self::Use => "use",
            Self::Const => "const",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Match => "match",
            Self::Break => "break",
            Self::Continue => "continue",
            Self::Fn => "fn",
            Self::Type => "type",
            Self::Resource => "resource",
            Self::Req => "req",
            Self::Ens => "ens",
            Self::Inv => "inv",
            Self::Dec => "dec",
            Self::Eff => "eff",
            Self::Own => "own",
            Self::View => "view",
            Self::Let => "let",
            Self::If => "if",
            Self::Else => "else",
            Self::While => "while",
            Self::For => "for",
            Self::In => "in",
            Self::Ret => "ret",
            Self::New => "new",
            Self::Transition => "transition",
            Self::Consume => "consume",
            Self::True => "true",
            Self::False => "false",
            Self::I64 => "i64",
            Self::Bool => "bool",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::Comma => ",",
            Self::Colon => ":",
            Self::ColonColon => "::",
            Self::Semi => ";",
            Self::Dot => ".",
            Self::DotDot => "..",
            Self::DotDotEq => "..=",
            Self::At => "@",
            Self::Arrow => "->",
            Self::FatArrow => "=>",
            Self::Iff => "<=>",
            Self::Question => "?",
            Self::Plus => "+",
            Self::WrapAdd => "+%",
            Self::WrapSub => "-%",
            Self::WrapMul => "*%",
            Self::WrapAddEq => "+%=",
            Self::WrapSubEq => "-%=",
            Self::WrapMulEq => "*%=",
            Self::PlusEq => "+=",
            Self::MinusEq => "-=",
            Self::StarEq => "*=",
            Self::SlashEq => "/=",
            Self::PercentEq => "%=",
            Self::Minus => "-",
            Self::Star => "*",
            Self::Slash => "/",
            Self::Percent => "%",
            Self::Amp => "&",
            Self::Pipe => "|",
            Self::Caret => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Eq => "=",
            Self::EqEq => "==",
            Self::Bang => "!",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::AndAnd => "&&",
            Self::OrOr => "||",
            Self::Ident(name) => name,
            Self::Int(n) => return write!(f, "'{n}'"),
            Self::IntMinMag => "9223372036854775808",
            Self::WideMagnitude(n) => return write!(f, "'{n}'"),
            Self::Float(bits) => return write!(f, "'{}'", f64::from_bits(*bits)),
            Self::Format(_) => return f.write_str("format string"),
            Self::Str(_) => return f.write_str("string literal"),
            Self::Eof => return f.write_str("end of file"),
        };
        write!(f, "'{spelling}'")
    }
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

fn magnitude(value: u64) -> TokenKind {
    match i64::try_from(value) {
        Ok(n) => TokenKind::Int(n),
        Err(_) if value == i64::MIN.unsigned_abs() => TokenKind::IntMinMag,
        Err(_) => TokenKind::WideMagnitude(value),
    }
}

fn skip_digits(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
        i += 1;
    }
    i
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    tokenize_with_file(src, 0)
}

pub(crate) fn unescape(c: char) -> char {
    match c {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '0' => '\0',
        other => other,
    }
}

fn decoded(text: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let mut chars = text.char_indices();
    std::iter::from_fn(move || {
        let (at, mut c) = chars.next()?;
        if c == '\\' {
            c = unescape(chars.next()?.1);
        }
        Some((at, c))
    })
}

pub(crate) fn format_capture(text: &str) -> Option<(Cow<'_, str>, &str)> {
    if let Some(end) = capture_end(text.char_indices()) {
        return Some((Cow::Borrowed(&text[..end]), &text[end + 1..]));
    }
    let end = capture_end(decoded(text))?;
    let capture = decoded(&text[..end]).map(|(_, c)| c).collect();
    Some((Cow::Owned(capture), &text[end + 1..]))
}

fn capture_end(chars: impl Iterator<Item = (usize, char)>) -> Option<usize> {
    let mut depth = 0usize;
    let mut chars = chars.peekable();
    while let Some((at, c)) = chars.next() {
        match c {
            '{' => depth += 1,
            '}' if depth == 0 => return Some(at),
            '}' => depth -= 1,
            '\\' => return None,
            '"' | '\'' => loop {
                match chars.next()?.1 {
                    '\\' => {
                        chars.next()?;
                    }
                    quote if quote == c => break,
                    _ => {}
                }
            },
            '/' if matches!(chars.peek(), Some((_, '/'))) => {
                chars.find(|(_, c)| *c == '\n')?;
            }
            _ => {}
        }
    }
    None
}

pub fn tokenize_with_file(src: &str, file_id: u32) -> Result<Vec<Token>, String> {
    tokenize_at(src, Span::with_file(file_id, 1, 1))
}

pub(crate) fn tokenize_at(src: &str, start: Span) -> Result<Vec<Token>, String> {
    lex(src, start, |_| {}).map_err(|issue| issue.message)
}

pub fn tokenize_with_ranges(
    src: &str,
    file_id: u32,
) -> Result<(Vec<Token>, Vec<ByteRange>), String> {
    tokenize_with_issues(src, file_id).map_err(|issue| issue.message)
}

pub fn tokenize_with_issues(
    src: &str,
    file_id: u32,
) -> Result<(Vec<Token>, Vec<ByteRange>), ParseIssue> {
    let mut ranges = Vec::new();
    let tokens = lex(src, Span::with_file(file_id, 1, 1), |range| {
        ranges.push(range)
    })?;
    Ok((tokens, ranges))
}

fn lex(src: &str, start: Span, mut range: impl FnMut(ByteRange)) -> Result<Vec<Token>, ParseIssue> {
    let bytes = src.as_bytes();
    let mut i = if src.starts_with('\u{feff}') { 3 } else { 0 };
    let file_id = start.file_id;
    let mut line = start.line;
    let mut col = start.col + usize::from(i != 0);
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch == ' ' || ch == '\t' || ch == '\r' {
            i += 1;
            col += 1;
            continue;
        }
        if ch == '\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if ch == '/' && i + 1 < bytes.len() && bytes[i + 1] as char == '/' {
            let start = i;
            while i < bytes.len() && bytes[i] as char != '\n' {
                i += 1;
            }
            if i == bytes.len() {
                col += src[start..i].chars().count();
            }
            continue;
        }

        let span = Span::with_file(file_id, line, col);
        let token_start = i;
        let error = |span: Span, start, end, detail: &str| ParseIssue {
            message: format!("line {}:{}: {detail}", span.line, span.col),
            span,
            range: Some(ByteRange {
                file_id,
                start,
                end,
            }),
            edits: Vec::new(),
        };
        let invalid = |end, detail: &str| error(span, token_start, end, detail);
        if ch == '/' && bytes.get(i + 1) == Some(&b'*') {
            return Err(invalid(
                i + 2,
                "WORD uses `//` line comments; `/* ... */` block comments are not supported",
            ));
        }
        let unexpected = |start: usize, line, col, detail: &str| {
            let end = start + src[start..].chars().next().map_or(0, char::len_utf8);
            error(Span::with_file(file_id, line, col), start, end, detail)
        };
        let mut emit = |tokens: &mut Vec<Token>, kind, end| {
            tokens.push(Token { kind, span });
            range(ByteRange {
                file_id,
                start: token_start,
                end,
            });
        };

        // Multiline string literal `"""..."""`
        if ch == '"' && i + 2 < bytes.len() && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            i += 3;
            col += 3;
            let mut s = String::new();
            let mut closed = false;
            while i < bytes.len() {
                if i + 2 < bytes.len()
                    && bytes[i] == b'"'
                    && bytes[i + 1] == b'"'
                    && bytes[i + 2] == b'"'
                {
                    i += 3;
                    col += 3;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    s.push('\n');
                    i += 1;
                    line += 1;
                    col = 1;
                    continue;
                }
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    let esc = match bytes[i + 1] {
                        b'n' => Some('\n'),
                        b'r' => Some('\r'),
                        b't' => Some('\t'),
                        b'0' => Some('\0'),
                        b'\\' => Some('\\'),
                        b'"' => Some('"'),
                        _ => None,
                    };
                    if let Some(ec) = esc {
                        s.push(ec);
                        i += 2;
                        col += 2;
                        continue;
                    }
                }
                let c = src[i..].chars().next().unwrap();
                s.push(c);
                i += c.len_utf8();
                col += 1;
            }
            if !closed {
                return Err(invalid(i, "unterminated multiline string literal"));
            }
            emit(&mut tokens, TokenKind::Str(s), i);
            continue;
        }

        let formatted = ch == 'f' && bytes.get(i + 1) == Some(&b'"');
        if formatted {
            i += 1;
            col += 1;
        }
        if ch == '"' || formatted {
            i += 1;
            col += 1;
            let mut s = String::new();
            let mut scan_captures = formatted;
            while i < bytes.len() && bytes[i] != b'"' {
                if scan_captures && bytes[i] == b'{' {
                    let len = if bytes.get(i + 1) == Some(&b'{') {
                        Some(2)
                    } else {
                        format_capture(&src[i + 1..]).map(|(_, tail)| src.len() - tail.len() - i)
                    };
                    if let Some(len) = len {
                        let part = &src[i..i + len];
                        s.push_str(part);
                        for c in part.chars() {
                            if c == '\n' {
                                line += 1;
                                col = 1;
                            } else {
                                col += 1;
                            }
                        }
                        i += len;
                        continue;
                    }
                    scan_captures = false;
                }
                let escaped = bytes[i] == b'\\' && i + 1 < bytes.len();
                if escaped {
                    i += 1;
                    col += 1;
                }
                let c = src[i..].chars().next().unwrap();
                if escaped && formatted {
                    s.push('\\');
                }
                s.push(if escaped && !formatted {
                    unescape(c)
                } else {
                    c
                });
                i += c.len_utf8();
                if c == '\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
            }
            if i >= bytes.len() {
                return Err(invalid(i, "unterminated string literal"));
            }
            i += 1;
            col += 1;
            let kind = if formatted {
                TokenKind::Format(s)
            } else {
                TokenKind::Str(s)
            };
            emit(&mut tokens, kind, i);
            continue;
        }

        if ch == '\'' {
            i += 1;
            col += 1;
            if i >= bytes.len() {
                return Err(invalid(i, "unterminated char literal"));
            }
            let val: u8 = if bytes[i] as char == '\\' {
                i += 1;
                col += 1;
                if i >= bytes.len() {
                    return Err(invalid(i, "unterminated escape in char literal"));
                }
                if !bytes[i].is_ascii() {
                    return Err(unexpected(
                        i,
                        line,
                        col,
                        "non-ASCII character in char literal",
                    ));
                }
                let esc = match bytes[i] as char {
                    'n' => b'\n',
                    'r' => b'\r',
                    't' => b'\t',
                    '0' => 0,
                    '\\' => b'\\',
                    '\'' => b'\'',
                    '"' => b'"',
                    other => other as u8,
                };
                i += 1;
                col += 1;
                esc
            } else {
                let b = bytes[i];
                if b == b'\'' {
                    return Err(unexpected(i, line, col, "unescaped `'` in char literal"));
                }
                if !b.is_ascii() {
                    return Err(unexpected(
                        i,
                        line,
                        col,
                        "non-ASCII character in char literal",
                    ));
                }
                i += 1;
                col += 1;
                b
            };
            if bytes[i - 1] == b'\n' {
                line += 1;
                col = 1;
            }
            if i >= bytes.len() || bytes[i] as char != '\'' {
                return Err(unexpected(
                    i,
                    line,
                    col,
                    "expected closing `'` in char literal",
                ));
            }
            i += 1;
            col += 1;
            emit(&mut tokens, TokenKind::Int(val as i64), i);
            continue;
        }

        if ch.is_ascii_digit() {
            if ch == '0'
                && i + 1 < bytes.len()
                && (bytes[i + 1] as char == 'x' || bytes[i + 1] as char == 'X')
            {
                i += 2;
                col += 2;
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_hexdigit()
                        || (i > start
                            && bytes[i] == b'_'
                            && bytes.get(i + 1).is_some_and(u8::is_ascii_hexdigit)))
                {
                    i += 1;
                    col += 1;
                }
                let text = &src[start..i];
                let raw = u64::from_str_radix(&text.replace('_', ""), 16)
                    .map_err(|_| invalid(i, &format!("invalid hex literal '0x{text}'")))?;
                emit(&mut tokens, magnitude(raw), i);
                continue;
            }
            let start = i;
            i = skip_digits(bytes, i);
            let mut is_float = false;
            if !matches!(
                tokens.last(),
                Some(Token {
                    kind: TokenKind::Dot,
                    ..
                })
            ) {
                if bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
                    i = skip_digits(bytes, i + 1);
                    is_float = true;
                }
                if matches!(bytes.get(i), Some(b'e' | b'E')) {
                    let sign = usize::from(matches!(bytes.get(i + 1), Some(b'+' | b'-')));
                    if bytes.get(i + 1 + sign).is_some_and(u8::is_ascii_digit) {
                        i = skip_digits(bytes, i + 1 + sign);
                        is_float = true;
                    }
                }
            }
            col += i - start;
            if is_float {
                let text: String = src[start..i].chars().filter(|&c| c != '_').collect();
                let mantissa_nonzero = text
                    .bytes()
                    .take_while(|b| !matches!(b, b'e' | b'E'))
                    .any(|b| matches!(b, b'1'..=b'9'));
                let value = text
                    .parse::<f64>()
                    .ok()
                    .filter(|v| v.is_finite() && (*v != 0.0 || !mantissa_nonzero))
                    .ok_or_else(|| {
                        invalid(i, &format!("float literal '{text}' is out of f64 range"))
                    })?;
                emit(&mut tokens, TokenKind::Float(value.to_bits()), i);
                continue;
            }
            let text: String = src[start..i].chars().filter(|&c| c != '_').collect();
            let raw: u64 = text
                .parse()
                .map_err(|_| invalid(i, &format!("invalid integer literal '{text}'")))?;
            emit(&mut tokens, magnitude(raw), i);
            continue;
        }

        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] as char == '_')
            {
                i += 1;
                col += 1;
            }
            let text = &src[start..i];
            let kind = match text {
                "import" => TokenKind::Import,
                "pub" => TokenKind::Pub,
                "use" => TokenKind::Use,
                "const" => TokenKind::Const,
                "struct" => TokenKind::Struct,
                "enum" => TokenKind::Enum,
                "match" => TokenKind::Match,
                "break" => TokenKind::Break,
                "continue" => TokenKind::Continue,
                "fn" => TokenKind::Fn,
                "type" => TokenKind::Type,
                "resource" => TokenKind::Resource,
                "req" => TokenKind::Req,
                "ens" => TokenKind::Ens,
                "inv" => TokenKind::Inv,
                "dec" => TokenKind::Dec,
                "eff" => TokenKind::Eff,
                "own" => TokenKind::Own,
                "view" => TokenKind::View,
                "let" => TokenKind::Let,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "while" => TokenKind::While,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "ret" => TokenKind::Ret,
                "new" => TokenKind::New,
                "transition" => TokenKind::Transition,
                "consume" => TokenKind::Consume,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "i64" => TokenKind::I64,
                "bool" => TokenKind::Bool,
                _ => TokenKind::Ident(text.to_string()),
            };
            emit(&mut tokens, kind, i);
            continue;
        }

        let wrapping_update = match bytes.get(i..i + 3) {
            Some(b"+%=" | b"+=%") => Some(TokenKind::WrapAddEq),
            Some(b"-%=") => Some(TokenKind::WrapSubEq),
            Some(b"*%=") => Some(TokenKind::WrapMulEq),
            _ => None,
        };
        if let Some(kind) = wrapping_update {
            i += 3;
            emit(&mut tokens, kind, i);
            col += 3;
            continue;
        }
        if ch == '.' && i + 2 < bytes.len() && bytes[i + 1] == b'.' && bytes[i + 2] == b'=' {
            i += 3;
            emit(&mut tokens, TokenKind::DotDotEq, i);
            col += 3;
            continue;
        }
        if ch == '<' && i + 2 < bytes.len() && bytes[i + 1] == b'=' && bytes[i + 2] == b'>' {
            i += 3;
            emit(&mut tokens, TokenKind::Iff, i);
            col += 3;
            continue;
        }

        let next = if i + 1 < bytes.len() {
            Some(bytes[i + 1] as char)
        } else {
            None
        };
        let two = match (ch, next) {
            ('+', Some('%')) => Some(TokenKind::WrapAdd),
            ('-', Some('%')) => Some(TokenKind::WrapSub),
            ('*', Some('%')) => Some(TokenKind::WrapMul),
            ('+', Some('=')) => Some(TokenKind::PlusEq),
            ('-', Some('=')) => Some(TokenKind::MinusEq),
            ('*', Some('=')) => Some(TokenKind::StarEq),
            ('/', Some('=')) => Some(TokenKind::SlashEq),
            ('%', Some('=')) => Some(TokenKind::PercentEq),
            ('-', Some('>')) => Some(TokenKind::Arrow),
            ('=', Some('>')) => Some(TokenKind::FatArrow),
            (':', Some(':')) => Some(TokenKind::ColonColon),
            ('.', Some('.')) => Some(TokenKind::DotDot),
            ('=', Some('=')) => Some(TokenKind::EqEq),
            ('!', Some('=')) => Some(TokenKind::Ne),
            ('<', Some('=')) => Some(TokenKind::Le),
            ('>', Some('=')) => Some(TokenKind::Ge),
            ('<', Some('<')) => Some(TokenKind::Shl),
            ('>', Some('>')) => Some(TokenKind::Shr),
            ('&', Some('&')) => Some(TokenKind::AndAnd),
            ('|', Some('|')) => Some(TokenKind::OrOr),
            _ => None,
        };
        if let Some(kind) = two {
            i += 2;
            emit(&mut tokens, kind, i);
            col += 2;
            continue;
        }

        let one = match ch {
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            '[' => TokenKind::LBracket,
            ']' => TokenKind::RBracket,
            ',' => TokenKind::Comma,
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semi,
            '.' => TokenKind::Dot,
            '@' => TokenKind::At,
            '+' => TokenKind::Plus,
            '-' => TokenKind::Minus,
            '*' => TokenKind::Star,
            '/' => TokenKind::Slash,
            '%' => TokenKind::Percent,
            '&' => TokenKind::Amp,
            '|' => TokenKind::Pipe,
            '^' => TokenKind::Caret,
            '=' => TokenKind::Eq,
            '!' => TokenKind::Bang,
            '<' => TokenKind::Lt,
            '>' => TokenKind::Gt,
            '?' => TokenKind::Question,
            _ => {
                let ch = src[i..].chars().next().unwrap();
                return Err(unexpected(
                    i,
                    line,
                    col,
                    &format!("unexpected character '{ch}'"),
                ));
            }
        };
        i += 1;
        emit(&mut tokens, one, i);
        col += 1;
    }

    range(ByteRange {
        file_id,
        start: i,
        end: i,
    });
    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::with_file(file_id, line, col),
    });
    Ok(tokens)
}
