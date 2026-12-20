# Search counterexamples to the *formal* Lean statement (eigenvector version):
# simple graph A (any, possibly disconnected), positive v1 (any), eigenvectors v2..v5 with
# pairwise distinct eigenvalues, each orthogonal to v1, such that every nonzero b in {0,1}^n
# has b.v_m = 0 for some m.
import itertools, numpy as np, networkx as nx, sys
from scipy.optimize import linprog
R = int(sys.argv[1]) if len(sys.argv)>1 else 1
def has_pos_orth(vs):
    # exists x >= 1 with v.x = 0 for all v
    M = np.array(vs, float); n = M.shape[1]
    r = linprog(np.zeros(n), A_eq=M, b_eq=np.zeros(len(vs)), bounds=[(1,None)]*n, method='highs')
    return r.status == 0
found = 0
import subprocess
NG=int(sys.argv[2])
for line in subprocess.run(['nauty-geng','-q',str(NG)],capture_output=True,text=True).stdout.split():
    G=nx.from_graph6_bytes(line.encode())
    n = G.number_of_nodes()
    if n < 3: continue
    A = nx.to_numpy_array(G, nodelist=range(n)).astype(int)
    vals = range(-R, R+1)
    V = np.array(list(itertools.product(vals, repeat=n)), dtype=int)
    V = V[(V>0).any(1) & (V<0).any(1)]  # mixed signs needed to be orthogonal to a positive vector
    AV = V @ A.T
    B = np.array(list(itertools.product([0,1], repeat=n)), dtype=int)[1:]
    groups = {}
    for lam in range(-n, n):
        ok = (AV == lam*V).all(1)
        if not ok.any(): continue
        W = V[ok]
        Z = (B @ W.T) == 0  # (2^n-1) x k
        masks = {}
        for j in range(W.shape[0]):
            key = np.packbits(Z[:,j]).tobytes()
            if key not in masks: masks[key] = (W[j], Z[:,j])
        groups[lam] = list(masks.values())
    lams = list(groups)
    if len(lams) < 4: continue
    full = B.shape[0]
    for L in itertools.combinations(lams, 4):
        for combo in itertools.product(*[groups[l] for l in L]):
            cov = combo[0][1] | combo[1][1] | combo[2][1] | combo[3][1]
            if cov.all():
                vs = [c[0] for c in combo]
                if has_pos_orth(vs):
                    print("CEX n=%d edges=%s lams=%s vs=%s" % (n, sorted(G.edges()), L, [list(v) for v in vs]), flush=True)
                    found += 1
                    if found >= 5: sys.exit()
print("done found", found)
