#[path = "../src/scan.rs"]
mod scan;

use scan::{Piece, Scan};
use word_parse::lexer::TokenKind;

#[test]
fn scan_keeps_raw_literals_and_only_real_comments() {
    let text = "\t\"한\\\"//🦀\"// 끝 \t\r\n'\\n' \"\"\"a\r\n//é\"\"\"..=1//last";
    let scan = Scan::new(text).unwrap();
    let pieces: Vec<_> = scan
        .pieces()
        .into_iter()
        .map(|piece| {
            let raw = &text[piece.span()];
            match piece {
                Piece::Token(kind, _) => {
                    assert_ne!(*kind, TokenKind::Eof);
                    (false, raw)
                }
                Piece::Comment(_) => (true, raw),
            }
        })
        .collect();
    assert_eq!(
        pieces,
        [
            (false, "\"한\\\"//🦀\""),
            (true, "// 끝"),
            (false, "'\\n'"),
            (false, "\"\"\"a\r\n//é\"\"\""),
            (false, "..="),
            (false, "1"),
            (true, "//last")
        ]
    );
    assert_eq!(scan.spans.last(), Some(&(text.len()..text.len())));
}
