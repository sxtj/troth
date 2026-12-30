fn find(a: &[i64], target: i64) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] == target {
            return mid;
        }
        if a[mid] < target { lo = mid + 1 } else { hi = mid }
    }
    a.len()
}

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut a: Vec<i64> = (0..100000).collect();
    let mut sum = 0;
    for i in 0..n {
        let k = i % 100000;
        sum += find(&a, k as i64);
        a[k] = k as i64;
    }
    println!("{sum}");
}
