#!/usr/bin/env python3
"""True contracts whose indices are guarded. Both versions should verify them. TROTH and OLD as for oracle.py.

    python3 tools/limit.py --seconds 100 4 python3 research/reviews/indices/guarded.py
"""
import os, subprocess, tempfile

CONTRACTS = {
'grid': "fn f(a:[u8],w:u64,h:u64,i:u64,j:u64) requires { a.len()==w*h, i<h, j<w, a[i*w+j]==0 } { }",
'grid ens': "fn f(a:[u8],w:u64,h:u64) requires { a.len()==w*h } ensures { forall i in 0..h: forall j in 0..w: a[i*w+j]>=0 } { }",
'grid req': "fn f(a:[u8],w:u64,h:u64) requires { a.len()==w*h, forall i in 0..h: forall j in 0..w: a[i*w+j]==0 } { }",
'grid 1d': "fn f(a:[u8],w:u64,h:u64) requires { w == 3, a.len()==w*h, forall i in 0..h: a[i*w]==0 } { }",
'perm': "fn f(a:[u8],b:[u8],i:u64) requires { permutation(a,b), i<a.len(), b[i]==0 } { }",
'arreq': "fn f(a:[u8],b:[u8],i:u64) requires { a==b, i<a.len(), b[i]==0 } { }",
'half': "fn f(a:[u8]) requires { a.len()>0, a[a.len()/2]==0 } { }",
'mid': "fn f(a:[u8],lo:u64,hi:u64) requires { lo<hi, hi<=a.len(), a[(lo+hi)/2]==0 } { }",
'rem': "fn f(a:[u8],i:u64) requires { a.len()>4, a[i%4]==0 } { }",
'indirect': "fn f(a:[u8],p:[u64],b:[u8]) requires { p.len()==b.len(), forall k in 0..p.len(): p[k]<a.len(), forall k in 0..p.len(): a[p[k]]==b[k] } { }",
'indirect spec': "spec fn ok(a:[u8],p:[u64])->bool { forall k in 0..p.len(): p[k]<a.len() } spec fn g(a:[u8],p:[u64])->bool { forall k in 0..p.len(): a[p[k]]==0 } fn f(a:[u8],p:[u64]) requires { ok(a,p), g(a,p) } { } fn h(a:[u8],p:[u64]) requires { ok(a,p), g(a,p) } { f(a,p); }",
'exists guard': "fn f(a:[u8],i:u64) requires { exists k in 0..a.len(): k>=i, a[i]==0 } { }",
'exists': "fn f(a:[u8],p:[u64]) requires { a.len()>0, forall k in 0..p.len(): exists j in 0..a.len(): p[k]==j, forall k in 0..p.len(): a[p[k]]==0 } { }",
'adjacent': "fn f(a:[u8]) requires { forall i in 0..a.len()-1: a[i]<=a[i+1] } ensures { forall i in 1..a.len(): a[i-1]<=a[i] } { }",
'reverse': "fn f(a:[u8],b:[u8]) requires { a.len()==b.len(), forall i in 0..a.len(): a[i]==b[a.len()-1-i] } { }",
'loopidx': "fn f(a:[u8],p:&mut [u64]) requires { a.len()>0 } ensures { forall k in 0..final(p).len(): a[final(p)[k]]==a[0] } { let mut i:u64=0; while i<p.len() invariant { i<=p.len(), forall k in 0..i: p[k]<a.len(), forall k in 0..i: a[p[k]]==a[0] } decreases p.len()-i { p[i]=0; i=i+1; } }",
'loopidx1': "fn f(a:[u8],p:&mut [u64]) requires { a.len()>0 } ensures { forall k in 0..final(p).len(): final(p)[k]<a.len() && a[final(p)[k]]==a[0] } { let mut i:u64=0; while i<p.len() invariant { i<=p.len(), forall k in 0..i: p[k]<a.len() && a[p[k]]==a[0] } decreases p.len()-i { p[i]=0; i=i+1; } }",
'match guard': "enum M{A(u64),B} spec fn v(a:[u8],m:M)->bool{match m {M::A(k)=>k<a.len(),M::B=>true}} fn f(a:[u8],m:M) requires { v(a,m), match m {M::A(k)=>a[k]==0,M::B=>true} } { }",
'implies chain': "fn f(a:[u8],i:u64,b:bool) requires { b==>i<a.len(), b==>a[i]==0 } { }",
'if value': "fn f(a:[u8],i:u64) requires { a.len()>0, a[if i<a.len() {i} else {0}]==0 } { }",
'max': "spec fn cap(i:u64,n:u64)->u64{ if i<n {i} else {n-1} } fn f(a:[u8],i:u64,j:u64) requires { a.len()>0 } ensures { a[cap(i,a.len())]+a[cap(j,a.len())]>=0 } { }",
'two spec': "spec fn at(a:[u8],i:i64)->u8 { if 0<=i && i<a.len() {a[i]} else {0} } fn f(a:[u8]) ensures { forall i in -3..a.len()+3: at(a,i)<256 } { }",
'mod len': "fn f(a:[u8],h:u64,n:u64) requires { h<a.len(), n<=a.len(), forall k in 0..n: a[if h+k<a.len() {h+k} else {h+k-a.len()}]==0 } { }",
'square': "fn f(a:[u8],i:u64) requires { i*i<a.len(), a[i]==0 } { }",
'mutparam': "fn f(m:&mut [u8],i:u64) requires { i<m.len(), m[i]==0 } ensures { final(m).len()==0 && old(m)[i]==0 } { m=[0;0]; }",
'mutparam2': "fn f(m:&mut [u8], mut n:[u8]) requires { m[0]==0, n[1]==0, m.len()>0, n.len()>1 } ensures { old(n)[1]==0 } { m=[0;0]; n=[0;0]; }",
}


def verifies(troth, src):
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/a.troth", "w").write(src)
        return subprocess.run([troth, "prove", f"{d}/a.troth"], capture_output=True).returncode == 0


for name, src in CONTRACTS.items():
    print(f"{name:15} next: {verifies(os.environ['OLD'], src)}  now: {verifies(os.environ['TROTH'], src)}")
