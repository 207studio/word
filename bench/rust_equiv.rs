fn clamp(x: i64, lo: i64, hi: i64) -> i64 {
    assert!(lo <= hi);
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    x
}

fn safe_div(a: i64, b: i64) -> i64 {
    assert!(a >= 0 && b > 0);
    a / b
}

fn sum_to(n: i64) -> i64 {
    let mut i = 0;
    let mut acc = 0;
    while i < n {
        acc += i;
        i += 1;
    }
    acc
}

fn sum_arr5(arr: &[i64; 5]) -> i64 {
    let mut i = 0;
    let mut total = 0;
    while i < 5 {
        total += arr[i];
        i += 1;
    }
    total
}

fn main() {
    let clamped = clamp(250, 0, 100);
    println!("{}", clamped);
    let q = safe_div(clamped, 4);
    println!("{}", q);
    let s = sum_to(101);
    println!("{}", s);
    let data = [10, 20, 30, 40, 50];
    let arr_total = sum_arr5(&data);
    println!("{}", arr_total);
    println!("1");
}
