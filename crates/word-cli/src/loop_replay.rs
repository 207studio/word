use std::env;
use std::fs;
use word_parse::{lexer::tokenize, Parser};
use word_verify::loop_replay::{install, Property, Replay};

fn positive(value: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .ok()
        .filter(|v| *v > 0)
        .ok_or_else(|| format!("expected positive index, got {value:?}"))
}

fn add_property(replay: &mut Replay, row: &str) -> Result<(), String> {
    let fields = row.split('\t').collect::<Vec<_>>();
    let [file, line, col, ordinal, kind, predicate] = fields.as_slice() else {
        return Err("expected six tab-separated fields".into());
    };
    let file = fs::canonicalize(file).map_err(|e| format!("{file}: {e}"))?;
    let location = (file, positive(line)?, positive(col)?);
    let ordinal = positive(ordinal)?;
    let expr = Parser::new(tokenize(predicate)?).parse_complete_expr()?;
    let property = match *kind {
        "inv" => Property::Invariant(expr),
        "dec" => Property::Measure(expr),
        _ => return Err(format!("invalid loop clause {kind:?}")),
    };
    let clauses = replay.properties.entry(location).or_default();
    if clauses.insert(ordinal, property).is_some() {
        return Err(format!("repeated loop clause {ordinal}"));
    }
    Ok(())
}

pub fn configure(args: &[String]) -> Result<(), String> {
    let Some(path) = env::var_os("WORD_LOOP_REPLAY") else {
        return Ok(());
    };
    let mut cmd = args.iter().skip(1).map(String::as_str);
    let first = cmd.next();
    if first != Some("verify") && !(first == Some("ws") && cmd.next() == Some("verify")) {
        return Ok(());
    }
    if !args.iter().any(|s| s == "--no-cache") {
        return Err("loop replay requires --no-cache".into());
    }
    let input = fs::read_to_string(&path).map_err(|e| format!("{path:?}: {e}"))?;
    let mut replay = Replay {
        force_unknown: env::var_os("WORD_LOOP_FORCE_UNKNOWN").is_some_and(|v| v == "1"),
        written_only: env::var_os("WORD_LOOP_WRITTEN_ONLY").is_some_and(|v| v == "1"),
        ..Replay::default()
    };
    for (n, row) in input.lines().enumerate() {
        add_property(&mut replay, row).map_err(|e| format!("replay row {}: {e}", n + 1))?;
    }
    install(replay).map_err(str::to_owned)
}
