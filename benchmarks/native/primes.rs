fn sieve(n: u64) -> Vec<bool> {
    let mut composite = vec![false; n as usize];
    let mut i = 2;
    while i < n {
        if !composite[i as usize] {
            let mut j = i + i;
            while j < n {
                composite[j as usize] = true;
                j += i;
            }
        }
        i += 1;
    }
    composite
}

fn main() {
    let n: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let composite = sieve(n);
    let mut count: u64 = 0;
    let mut i = 2;
    while i < n {
        if !composite[i as usize] {
            count += 1;
        }
        i += 1;
    }
    println!("{count}");
}
