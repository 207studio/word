use std::process::Command;

use word_smt::fuzz;

fn mixed(seed: u64, count: usize) -> Vec<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_smt_oracle"))
        .args([
            "--mixed",
            &format!("--queries={count}"),
            &format!("--seed={seed}"),
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(String::from)
        .collect()
}

#[test]
fn mixed_stream_preserves_linear_queries_and_models_in_order() {
    let rows = mixed(2026, 80);
    assert_eq!(rows.len(), 80);
    let linear = rows.iter().enumerate().filter(|(id, _)| id % 5 != 4);
    for (index, (id, row)) in linear.enumerate() {
        let mut query = fuzz::query(2026, index as u64);
        query.id = id as u64;
        assert_eq!(row, &fuzz::json_line(&query, &fuzz::run(&query)));
    }
}

#[test]
fn extended_cases_replay_by_seed_and_vary_with_it() {
    let rows = mixed(2026, 160);
    assert_eq!(mixed(2026, 80), rows[..80]);
    let other = mixed(2027, 160);
    for (row, changed) in rows.iter().zip(other).skip(4).step_by(5) {
        assert_ne!(*row, changed);
    }
}
