# Adversarial search against the two *purely linear-algebraic* lemmas used by the main proof:
#  (B) single_twin_r5_controllable and (S) no_twin_star_controllable.
import itertools, sys, numpy as np
from scipy.optimize import linprog
n=int(sys.argv[1]); R=int(sys.argv[2]); which=sys.argv[3]
B=np.array(list(itertools.product([0,1],repeat=n)),dtype=np.int64)
vals=list(range(-R,R+1))
V=np.array(list(itertools.product(vals,repeat=n)),dtype=np.int64)
V=V[(V!=0).any(1)]
# canonical up to sign: first nonzero positive
first=np.array([row[row!=0][0] for row in V]); V=V[first>0]
Z=(B@V.T)==0   # 2^n x |V|
cnt=Z.sum(0)
supp=(V!=0).sum(1); neg=(V<0).sum(1)
eqmag=np.array([len(set(np.abs(r[r!=0])))==1 for r in V])
twin=eqmag&(supp==2)&(neg==1)
sig=lambda s,k: eqmag&(supp==s)&(neg==k)
N=2**n
tA=(8*cnt==3*N)&(sig(3,1)|sig(3,2)|sig(4,2))
tB=(16*cnt==5*N)&(sig(5,2)|sig(5,3)|sig(6,3))
tC=(128*cnt==35*N)&(sig(7,3)|sig(7,4)|sig(8,4))
tD=(4*cnt<=N)
def cover3(G, cand, extra_ok=None):
    # find 3 columns of cand covering all rows G
    M=Z[G][:,cand]
    keys={}
    for j in range(M.shape[1]):
        k=M[:,j].tobytes()
        keys.setdefault(k,j)
    idx=list(keys.values()); M=M[:,idx]; cols=[cand[i] for i in idx]
    # remove dominated
    order=np.argsort(-M.sum(0)); M=M[:,order]; cols=[cols[i] for i in order]
    m=M.shape[1]; sols=[]
    for a in range(m):
        for b in range(a,m):
            rest=~(M[:,a]|M[:,b])
            if not rest.any():
                hits=[c for c in range(m)]
            else:
                hits=np.where(M[rest].all(0))[0]
            for c in hits:
                trip=(cols[a],cols[b],cols[c])
                if extra_ok is None or extra_ok(trip):
                    return trip
    return None
def pos_orth(vs):
    M=np.array(vs,float)
    r=linprog(np.zeros(n),A_eq=M,b_eq=np.zeros(len(vs)),bounds=[(1,None)]*n,method='highs')
    return r.status==0
if which=='S':
    for i in np.where(tA)[0]:
        v2=V[i]
        if not (v2[:supp[i]]!=0).all(): continue  # WLOG support first
        G=np.where(B@v2!=0)[0]
        orth=(V@v2==0)
        for anchor_ok in [tB|tC|tD]:
            cand=np.where(orth&anchor_ok)[0]
            t=cover3(G,cand)
            print("S anchor",v2, "cover:", None if t is None else [list(V[c]) for c in t], flush=True)
if which=='B':
    v2=np.zeros(n,dtype=np.int64); v2[0]=1; v2[1]=-1
    G=np.where(B@v2!=0)[0]
    cand=np.where((V@v2==0)&~twin&(V>0).any(1)&(V<0).any(1))[0]
    def ok(trip):
        a,b,c=[V[t] for t in trip]
        if a@b or a@c or b@c: return False
        return pos_orth([a,b,c])
    # need orthogonality: do full search not first hit
    M=Z[G][:,cand]; found=None
    import collections
    for x in range(len(cand)):
        for y in range(x+1,len(cand)):
            if V[cand[x]]@V[cand[y]]: continue
            rest=~(M[:,x]|M[:,y])
            hits=np.where(M[rest].all(0))[0] if rest.any() else range(len(cand))
            for z in hits:
                if z<=y: continue
                if ok((cand[x],cand[y],cand[z])):
                    found=[list(V[cand[t]]) for t in (x,y,z)]; break
            if found: break
        if found: break
    print("B n=%d R=%d:"%(n,R), found)
