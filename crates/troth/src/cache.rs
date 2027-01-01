//! Certificates from earlier runs, as suggestions for the search.
//!
//! Nothing here is trusted. Each certificate goes through the same checks as one that was just found, and `trothck` decides. So
//! whatever the file has in it, the worst is lost time.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ffi::OsString;
use std::fs::File;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{ErrorKind, Read};
use std::path::PathBuf;
use std::sync::Arc;
use troth_core::{Cert, Ob, Var, sexpr};

/// The first line of the file. Another number means another format.
const HEADER: &str = "troth cache 1\n";
/// Bytes of the file. The oldest certificates that don't fit are forgotten.
const MAX_SIZE: usize = 64 << 20;
/// What reads, prints and drops certificates recurses. The deepest one of the JSON parser is 157.
const MAX_NESTING: usize = 2000;

/// A formula in two parts.
pub(crate) struct Fact {
    /// A hash of the text without the numbers of the variables. If two texts have the same one, or the next version of Rust computes
    /// it differently, a certificate doesn't fit, and that is noticed.
    shape: u64,
    /// These numbers, in the order of the text.
    vars: Vec<Var>,
}

impl Fact {
    pub(crate) fn new(text: &str) -> Fact {
        let mut vars = vec![];
        let shape = rename(text, |x| {
            vars.push(x);
            Some(0)
        });
        let mut hash = DefaultHasher::new();
        shape.hash(&mut hash);
        Fact { shape: hash.finish(), vars }
    }

    fn read(text: &str) -> Option<Fact> {
        let mut numbers = text.split(' ');
        let shape = numbers.next()?.parse().ok()?;
        Some(Fact { shape, vars: numbers.map(|x| x.parse().ok()).collect::<Option<_>>()? })
    }

    fn write(&self) -> String {
        self.vars.iter().fold(self.shape.to_string(), |text, x| format!("{text} {x}"))
    }
}

/// Changes the number of every variable in the text of a formula or certificate.
fn rename(text: &str, mut number: impl FnMut(Var) -> Option<Var>) -> Option<String> {
    let mut parts = text.split("(var ");
    let mut out = parts.next()?.to_string();
    for part in parts {
        let (x, rest) = part.split_once(')')?;
        out += &format!("(var {}){rest}", number(x.parse().ok()?)?);
    }
    Some(out)
}

/// The number that the first new variable of a certificate has.
fn fresh(facts: &[Arc<Fact>]) -> Var {
    facts.iter().flat_map(|f| &f.vars).max().map_or(0, |x| x.saturating_add(1))
}

/// Calls `f` on every position in the context that the certificate names.
fn positions(mut cert: &mut Cert, f: &mut dyn FnMut(&mut u32)) {
    loop {
        cert = match cert {
            Cert::Lin(sum) => return sum.iter_mut().for_each(|(i, _)| f(i)),
            Cert::Contra(i, j) => {
                f(i);
                return f(j);
            }
            Cert::Lem(_, c) => c,
            Cert::Expand(i, c) | Cert::Skolem(i, c) | Cert::Inst(i, _, c) | Cert::Elem(i, _, c) => {
                f(i);
                c
            }
            Cert::Cases(i, c, d) => {
                f(i);
                positions(c, f);
                d
            }
            Cert::Split(_, c, d) => {
                positions(c, f);
                d
            }
        }
    }
}

/// A line of the file: a certificate, and the facts that it needs. So it also fits where something else is known too, in another order,
/// or about variables with other numbers.
///
/// `GOAL;FRESH;FACT;FACT;..;CERTIFICATE`. In the certificate, the facts have the positions 0, 1, .., then comes the goal, and then what
/// the certificate adds.
struct Entry<'a> {
    /// The goal is the last one.
    facts: Vec<Fact>,
    fresh: Var,
    cert: &'a str,
}

impl Entry<'_> {
    fn read(line: &str) -> Option<Entry<'_>> {
        let (head, cert) = line.rsplit_once(';')?;
        let mut parts = head.split(';');
        let goal = Fact::read(parts.next()?)?;
        let fresh = parts.next()?.parse().ok()?;
        let facts = parts.map(Fact::read).chain([Some(goal)]).collect::<Option<_>>()?;
        Some(Entry { facts, fresh, cert })
    }

    /// What the certificate would be for an obligation with these facts.
    fn fit(&self, facts: &[Arc<Fact>], places: &HashMap<u64, Vec<usize>>) -> Option<Cert> {
        let (at, vars) = self.pair(facts, places)?;
        let fresh = fresh(facts);
        let text = rename(self.cert, |x| match x.checked_sub(self.fresh) {
            Some(new) => fresh.checked_add(new),
            None => vars.get(&x).copied(),
        })?;
        let mut depth = 0usize;
        let nested = |c| {
            match c {
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth > MAX_NESTING
        };
        if text.chars().any(nested) {
            return None;
        }
        let mut cert = Cert::read(sexpr::parse(&text).ok()?.first()?).ok()?;
        positions(&mut cert, &mut |i| {
            let added = || (*i - at.len() as u32).saturating_add(facts.len() as u32);
            *i = at.get(*i as usize).map_or_else(added, |j| *j as u32);
        });
        Some(cert)
    }

    /// For each fact of the entry, where there is one that says the same about other variables, and which these are. What is left open is
    /// guessed, because a wrong certificate does no harm.
    fn pair(
        &self,
        facts: &[Arc<Fact>],
        places: &HashMap<u64, Vec<usize>>,
    ) -> Option<(Vec<usize>, HashMap<Var, Var>)> {
        let goal = self.facts.len() - 1;
        if self.facts.len() > facts.len() {
            return None;
        }
        let mut vars: HashMap<Var, Var> = HashMap::new();
        let mut at = vec![None; self.facts.len()];
        let mut next = Some((goal, facts.len() - 1));
        while let Some((i, j)) = next {
            at[i] = Some(j);
            for (x, y) in self.facts[i].vars.iter().zip(&facts[j].vars) {
                if *vars.entry(*x).or_insert(*y) != *y {
                    return None;
                }
            }
            // The fact with the fewest choices comes next, because it may settle the others.
            next = None;
            let mut fewest = usize::MAX;
            for (i, fact) in self.facts.iter().enumerate().filter(|(i, _)| at[*i].is_none()) {
                let same = |j: &&usize| {
                    fact.vars.iter().zip(&facts[**j].vars).all(|(x, y)| vars.get(x).is_none_or(|z| z == y))
                };
                let fits: Vec<usize> = places.get(&fact.shape)?.iter().filter(same).copied().collect();
                let choices = fits.iter().map(|j| &facts[*j].vars).collect::<BTreeSet<_>>().len();
                if choices < fewest {
                    fewest = choices;
                    // Facts mostly stay in their order.
                    let before = at[..i].iter().rev().find_map(|j| *j);
                    let after = fits.iter().find(|j| before.is_none_or(|b| **j > b));
                    next = Some((i, *after.or(fits.first())?));
                }
                if choices == 1 {
                    break;
                }
            }
        }
        Some((at.into_iter().collect::<Option<_>>()?, vars))
    }
}

/// The line for a certificate that was found for an obligation with these facts.
pub(crate) fn entry(facts: &[Arc<Fact>], cert: &Cert) -> Arc<str> {
    let known = facts.len() as u32;
    let mut cert = cert.clone();
    let mut used = BTreeSet::from([known - 1]);
    positions(&mut cert, &mut |i| _ = *i < known && used.insert(*i));
    let used: Vec<u32> = used.into_iter().collect();
    positions(&mut cert, &mut |i| {
        *i = used.binary_search(i).map_or_else(|_| *i - known + used.len() as u32, |at| at as u32);
    });
    let mut line = format!("{};{}", facts[facts.len() - 1].write(), fresh(facts));
    used[..used.len() - 1].iter().for_each(|i| line += &format!(";{}", facts[*i as usize].write()));
    format!("{line};{cert}").into()
}

#[derive(Default)]
pub struct Cache {
    /// Without one, everything is gone at the end of the process.
    file: Option<PathBuf>,
    /// The newest first.
    lines: Vec<Arc<str>>,
    /// The lines for each shape of a goal.
    goals: HashMap<u64, Vec<usize>>,
}

impl Cache {
    /// With the file that `$TROTH_CACHE` names, if it does.
    pub fn from_env() -> Result<Cache, String> {
        let file = std::env::var_os("TROTH_CACHE").filter(|f| !f.is_empty());
        file.map_or_else(|| Ok(Cache::default()), |f| Cache::open(f.into()))
    }

    /// With what the file has, if there is one. An error if it is somebody else's, because it would be lost.
    pub fn open(file: PathBuf) -> Result<Cache, String> {
        let mut bytes = vec![];
        match File::open(&file).and_then(|f| f.take(MAX_SIZE as u64).read_to_end(&mut bytes)) {
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(format!("can't read the cache {}: {e}", file.display())),
            Ok(_) if bytes.is_empty() || bytes.starts_with(HEADER.as_bytes()) => {}
            Ok(_) => return Err(format!("{} isn't a cache of troth. Move it away", file.display())),
        }
        let lines = String::from_utf8_lossy(&bytes).lines().skip(1).map(Arc::from).collect();
        Ok(Cache { file: Some(file), ..Cache::default() }.with(lines))
    }

    /// The same file, but nothing in it counts any more.
    pub(crate) fn clear(&mut self) {
        *self = Cache { file: self.file.take(), ..Cache::default() };
    }

    /// Only the goals are read now. A line that is damaged doesn't count, here or in `find`.
    fn with(self, lines: Vec<Arc<str>>) -> Cache {
        let mut goals: HashMap<u64, Vec<usize>> = HashMap::new();
        for (i, line) in lines.iter().enumerate() {
            if let Some(shape) = line.split([' ', ';']).next().and_then(|x| x.parse().ok()) {
                goals.entry(shape).or_default().push(i);
            }
        }
        Cache { lines, goals, ..self }
    }

    /// A certificate for the obligation with these facts, and its line.
    pub(crate) fn find(&self, facts: &[Arc<Fact>], ob: &Ob) -> Option<(Cert, Arc<str>)> {
        let lines = self.goals.get(&facts.last()?.shape)?;
        let mut places: HashMap<u64, Vec<usize>> = HashMap::new();
        for (j, fact) in facts[..facts.len() - 1].iter().enumerate() {
            places.entry(fact.shape).or_default().push(j);
        }
        lines.iter().map(|i| &self.lines[*i]).find_map(|line| {
            let cert = Entry::read(line)?.fit(facts, &places)?;
            troth_prover::check(ob, &cert).then(|| (cert, line.clone()))
        })
    }

    /// Takes in the lines of certificates that `trothck` accepted, and writes the file if one of them is new.
    pub(crate) fn add(&mut self, lines: Vec<Arc<str>>) -> Result<(), String> {
        let old: HashSet<&Arc<str>> = self.lines.iter().collect();
        if lines.iter().all(|line| old.contains(line)) {
            return Ok(());
        }
        let (mut seen, mut size) = (HashSet::new(), HEADER.len());
        let mut kept = vec![];
        for line in lines.into_iter().chain(std::mem::take(&mut self.lines)) {
            if seen.insert(line.clone()) {
                size += line.len() + 1;
                if size > MAX_SIZE {
                    break;
                }
                kept.push(line);
            }
        }
        *self = std::mem::take(self).with(kept);
        let Some(file) = &self.file else { return Ok(()) };
        // Somebody else may read or write it now.
        let mut new = OsString::from(file);
        new.push(format!(".{}", std::process::id()));
        let text = self.lines.iter().fold(HEADER.to_string(), |text, line| text + line + "\n");
        std::fs::write(&new, text).and_then(|()| std::fs::rename(&new, file)).map_err(|e| {
            _ = std::fs::remove_file(&new);
            format!("can't write the cache {}: {e}", file.display())
        })
    }
}
