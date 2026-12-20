# Independent exhaustive check of Aguilar's conjecture on all connected graphs with n vertices:
# simple spectrum => exists b in {0,1}^n with (A,b) controllable. Exact confirmation via Krylov det.
import sys, subprocess, itertools, numpy as np, sympy as sp
from collections import Counter
n = int(sys.argv[1])
B = np.array(list(itertools.product([0,1], repeat=n)), dtype=float)[1:]
ones = np.ones(n)
def g6(line):
    data=[c-63 for c in line.strip().encode()]
    N=data[0]; bits=[]
    for d in data[1:]:
        for k in range(5,-1,-1): bits.append((d>>k)&1)
    A=np.zeros((N,N),dtype=int); k=0
    for j in range(1,N):
        for i in range(j):
            A[i,j]=A[j,i]=bits[k]; k+=1
    return A
def krylov_det(A,b):
    M=[list(map(int,b))]; v=np.array(b,dtype=object)
    Ao=A.astype(object)
    for _ in range(n-1):
        v=Ao.dot(v); M.append(list(v))
    return sp.Matrix(M).det(method='bareiss')
p = subprocess.Popen(['nauty-geng','-c','-q',str(n)], stdout=subprocess.PIPE, text=True)
stats=Counter(); rdist=Counter(); hard=[]
for line in p.stdout:
    A=g6(line); stats['graphs']+=1
    w,V=np.linalg.eigh(A.astype(float))
    gaps=np.diff(w)
    if gaps.min()<1e-6:
        # exact check of repeated root
        x=sp.symbols('x'); ch=sp.Matrix(A).charpoly(x).as_expr()
        if sp.degree(sp.gcd(ch, sp.diff(ch,x)),x)>0:
            stats['repeated']+=1; continue
        stats['tiny_gap_simple']+=1
    stats['simple']+=1
    P=np.abs(B@V)
    good=np.where(P.min(1)>1e-7)[0]
    if len(good)==0:
        print("NUMERIC FAIL", line.strip(), flush=True); stats['fail']+=1; continue
    if np.abs(ones@V).min()>1e-7:
        stats['ones_ok']+=1; b=ones
    else:
        stats['needs_other_b']+=1
        b=B[good[0]]
        x=sp.symbols('x'); r=len(sp.factor_list(sp.Matrix(A).charpoly(x).as_expr())[1])
        rdist[r]+=1
    if krylov_det(A,b)==0:
        print("EXACT FAIL", line.strip(), b, flush=True); stats['exactfail']+=1
print(n, dict(stats), "r-dist of non-1-controllable simple-spectrum graphs:", dict(sorted(rdist.items())), flush=True)
