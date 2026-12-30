fn fib(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let (a, b) = (fib(n - 1), fib(n - 2));
    if a > 1000000000000 || b > 1000000000000 {
        return 0;
    }
    a + b
}

fn main() {
    let n: u8 = std::env::args().nth(1).unwrap().parse().unwrap();
    println!("{}", fib(n as u64));
}
