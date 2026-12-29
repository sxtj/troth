#!/usr/bin/env python3
"""adapted.py SCRATCH: bugs from mutants.py that only lose facts or rename, with the proofs changed along. If SymExec.lean builds,
`Fn.obs_sound` holds in spite of the bug, and no proof will ever notice it."""
import shutil, subprocess, sys

S = sys.argv[1]
V={
 'drops-one-more':[("(st.hyps.length + 1)","(st.hyps.length + 2)")],
 'drops-one-less':[("(st.hyps.length + 1)","st.hyps.length")],
 'forgets-facts-of-else':[(" ++ under (.not c) (learned t)",""),(''' ++
        under (.not c) (t.hyps.drop (st.hyps.length + 1))''',''),('''(holdAll_append.mpr ⟨holdAll_append.mpr ⟨hst, under_eval''','''(holdAll_append.mpr ⟨hst, under_eval'''),(''' cases h⟩,
      under_eval fun h p hp => by
        rcases he with ⟨_, h'⟩ | ⟨rfl, _⟩
        · simp [Form.eval, h'] at h
        · exact hr.hyps p (List.mem_of_mem_drop hp)⟩)''',''' cases h⟩)''')],
 'forgets-value-of-else':[(", .imp (.not c) (d.2.same (j.look d.1) (t.look d.1))]","]"),
   ("  rcases hp with rfl | rfl <;> rcases he","  rcases hp with rfl <;> rcases he")],
 'pairs-lose-second':[("p :: q :: ps => .and p q :: pairs ps","p :: _ :: ps => p :: pairs ps"),("⟨⟨h.1, h.2.1⟩, pairs_eval","⟨h.1, pairs_eval")],
 'pairs-lose-odd':[("  | ps => ps\n\n/-- `ps` under","  | _ => []\n\n/-- `ps` under"),("  | [], h | [_], h => h\n","  | [], _ | [_], _ => by simp [pairs, holdAll]\n")],
 'no-pairs':[("Nat.repeat pairs 8 ps","Nat.repeat pairs 0 ps"),("rep 8 (h hc)","rep 0 (h hc)")],
 'join-order':[("(names Γ).reverse.filter","(names Γ).filter"),("List.mem_reverse.mpr (has_iff.mp hx)","has_iff.mp hx")],
 'other-side-reuses-names':[("{ st1.assume [.not r.1] with next := max st1.next (rs.2.elim 0 (·.next)) }","(st1.assume [.not r.1])"),("Later.trans ⟨Nat.le_max_left .., fun _ _ => rfl⟩ hl","hl")],
}
src=open('formal/Troth/SymExec.lean').read()
for n,reps in V.items():
    d=f'{S}/adapt'; shutil.rmtree(d,ignore_errors=True); subprocess.run(['cp','-Rc','formal',d],check=True)
    t=src
    for a,b in reps:
        if a not in t: print(n,'missing',a[:50])
        t=t.replace(a,b)
    open(f'{d}/Troth/SymExec.lean','w').write(t)
    p=subprocess.run(['lake','build','Troth.SymExec'],cwd=d,capture_output=True,text=True)
    print(n,'BUILDS' if p.returncode==0 else 'fails\n'+'\n'.join(l for l in p.stdout.splitlines() if 'error' in l)[:600],flush=True)
