fn sort(a: &mut [i64]) {
    let mut i = 1;
    while i < a.len() {
        let mut j = i;
        while j > 0 && a[j - 1] > a[j] {
            a.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
}

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut a: Vec<i64> = (0..n).map(|i| (n - i) as i64).collect();
    sort(&mut a);
    println!("{}", a.windows(2).filter(|w| w[0] <= w[1]).count());
}
