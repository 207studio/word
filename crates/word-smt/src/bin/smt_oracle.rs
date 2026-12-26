use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

use word_smt::{fuzz, SatResult};

struct Options {
    seed: u64,
    queries: usize,
    family: Option<fuzz::Family>,
    mixed: bool,
}

fn parse(args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut options = Options {
        seed: 2026,
        queries: 1000,
        family: None,
        mixed: false,
    };
    let mut args = args;
    while let Some(arg) = args.next() {
        if arg == "--mixed" {
            options.mixed = true;
            continue;
        }
        let (flag, inline) = match arg.split_once('=') {
            Some((flag, value)) => (flag.to_string(), Some(value.to_string())),
            None => (arg.clone(), None),
        };
        if !matches!(flag.as_str(), "--seed" | "--queries" | "--family") {
            return Err(format!("unknown argument `{arg}`"));
        }
        let value = inline
            .or_else(|| args.next())
            .ok_or_else(|| format!("missing value for `{flag}`"))?;
        let bad = || format!("invalid value `{value}` for `{flag}`");
        match flag.as_str() {
            "--seed" => options.seed = value.parse().map_err(|_| bad())?,
            "--queries" => options.queries = value.parse().map_err(|_| bad())?,
            _ => options.family = Some(fuzz::Family::from_name(&value).ok_or_else(bad)?),
        }
    }
    if options.mixed && options.family.is_some() {
        return Err("--mixed cannot be combined with --family".into());
    }
    Ok(options)
}

fn emit(options: &Options) -> io::Result<()> {
    let stride = fuzz::Family::ALL.len() as u64;
    let offset = options
        .family
        .and_then(|family| fuzz::Family::ALL.iter().position(|&f| f == family));
    let mut out = BufWriter::new(io::stdout().lock());
    let (mut sat, mut unsat, mut unknown) = (0usize, 0usize, 0usize);
    let mut theories = 0;
    for k in 0..options.queries as u64 {
        if options.mixed && k % 5 == 4 {
            writeln!(
                out,
                "{}",
                fuzz::theory::json_line(options.seed, k, theories)
            )?;
            theories += 1;
            continue;
        }
        let id = match offset {
            Some(offset) => k.wrapping_mul(stride).wrapping_add(offset as u64),
            None => k - theories,
        };
        let mut query = fuzz::query(options.seed, id);
        if options.mixed {
            query.id = k;
        }
        let result = fuzz::run(&query);
        match result {
            SatResult::Sat(_) => sat += 1,
            SatResult::Unsat => unsat += 1,
            SatResult::Unknown(_) => unknown += 1,
        }
        writeln!(out, "{}", fuzz::json_line(&query, &result))?;
    }
    out.flush()?;
    eprintln!(
        "smt_oracle: queries={} sat={sat} unsat={unsat} unknown={unknown} seed={} wordc_cases={theories}",
        options.queries, options.seed
    );
    Ok(())
}

fn main() -> ExitCode {
    let options = match parse(std::env::args().skip(1)) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("smt_oracle: {message}");
            return ExitCode::from(2);
        }
    };
    match emit(&options) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("smt_oracle: {error}");
            ExitCode::FAILURE
        }
    }
}
