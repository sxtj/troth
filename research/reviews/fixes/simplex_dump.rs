// Prints what `Rat` and `Simplex` answer on random inputs, for `simplex.py`. Goes at the end of `mod tests` in
// crates/prover/src/simplex.rs, in a copy of the repository. See README.md.

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n
    }
    /// Of any size, often at a limit, and often with a factor that others have too.
    fn int(&mut self, bits: u64) -> Int {
        let wide = (self.next() as u128) << 64 | self.next() as u128;
        let small = (wide >> (128 - 1 - self.below(bits))) as Int;
        let n = match self.below(12) {
            0 if bits > 100 => Int::MAX,
            1 if bits > 100 => Int::MIN,
            2 if bits > 100 => Int::MAX - self.below(5) as Int,
            3 if bits > 100 => 1 << self.below(127),
            4 | 5 => small.checked_mul(720720).unwrap_or(small),
            6 => self.below(4) as Int,
            _ => small,
        };
        if self.below(2) == 0 { n.checked_neg().unwrap_or(n) } else { n }
    }
    fn rat(&mut self, bits: u64) -> Rat {
        loop {
            if let Ok(q) = Rat::new(self.int(bits), self.int(bits).checked_abs().unwrap_or(1).max(1)) {
                return q;
            }
        }
    }
}

#[test]
fn dump_numbers() {
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    for i in 0..400_000 {
        let bits = [20, 40, 64, 90, 127][i % 5];
        let [a, b, c] = [r.rat(bits), r.rat(bits), r.rat(bits)];
        let show = |q: Res<Rat>| q.map_or("- -".into(), |q| format!("{} {}", q.n, q.d));
        let div = if b.n == 0 { Err(Reason::Overflow) } else { a.div(b) };
        let order = a.cmp(b).map_or("-".into(), |o| (o as i32).to_string());
        println!(
            "R {} {} {} {} {} {} | {} | {} | {} | {} | {order} | {}",
            a.n, a.d, b.n, b.d, c.n, c.d, show(a.add_mul(b, c)), show(a.mul(b)), show(div), show(a.sub(b)), a.floor()
        );
    }
}

/// Random constraints, with `snapshot`, `restore`, `check` and `check_rounded` in between.
#[test]
fn dump_simplex() {
    let mut r = Rng(0xdead_beef_1234_5678);
    for round in 0..40_000 {
        let bits = [3, 6, 20, 40, 62, 90][round % 6];
        let mut lp = Simplex::new(1_000_000);
        let n = 1 + r.below(5) as usize;
        let atoms: Vec<usize> = (0..n).map(|_| lp.new_atom()).collect();
        println!("N {n}");
        let (mut marks, mut fact) = (vec![], 0);
        for _ in 0..4 + r.below(24) {
            match r.below(10) {
                0 => {
                    println!("M");
                    marks.push(lp.snapshot());
                }
                1 if !marks.is_empty() => {
                    println!("U");
                    if lp.restore(&marks.pop().unwrap()).is_err() {
                        println!("E restore");
                        break;
                    }
                }
                k => {
                    if k < 8 {
                        let mut form: Sum = vec![];
                        for &x in &atoms {
                            let c = if r.below(2) == 0 { r.int(bits.min(40)) } else { 0 };
                            if c != 0 {
                                form.push((x, c));
                            }
                        }
                        let (c, is_eq) = (r.int(bits), r.below(5) == 0);
                        let text: Vec<String> = form.iter().map(|(x, k)| format!("{x} {k}")).collect();
                        println!("A {fact} {c} {} {}", is_eq as u8, text.join(" "));
                        let result = lp.assert(fact, &form, c, is_eq);
                        fact += 1;
                        if !show_answer("a", &lp, &atoms, result, false) {
                            break;
                        }
                    }
                    let rounded = r.below(2) == 0;
                    let result = if rounded { lp.check_rounded() } else { lp.check() };
                    if !show_answer("c", &lp, &atoms, result, true) {
                        break;
                    }
                }
            }
        }
    }
}

/// Whether the search would go on.
fn show_answer(kind: &str, lp: &Simplex, atoms: &[usize], result: Res<Option<Farkas>>, values: bool) -> bool {
    match result {
        Ok(None) if values => {
            let all: Vec<String> = atoms.iter().map(|x| lp.value(*x)).map(|v| format!("{} {}", v.n, v.d)).collect();
            println!("V {}", all.join(" "));
            true
        }
        Ok(None) => true,
        Ok(Some(sum)) => {
            let all: Vec<String> = sum.iter().map(|(f, k)| format!("{f} {k}")).collect();
            println!("F {}", all.join(" "));
            false
        }
        Err(e) => {
            println!("E {kind} {e:?}");
            false
        }
    }
}
