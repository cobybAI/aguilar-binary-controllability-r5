import itertools, numpy as np
from fractions import Fraction
best={}
for s in range(2,8):
    B=np.array(list(itertools.product([0,1],repeat=s)))
    vals=[-4,-3,-2,-1,1,2,3,4]
    V=np.array(list(itertools.product(vals,repeat=s)))
    V=V[(V>0).any(1)&(V<0).any(1)]
    eq=(np.abs(V)==np.abs(V[:,:1])).all(1)
    Z=((B@V.T)==0).sum(0)
    zu=Z[~eq]; i=zu.argmax()
    print(s,"max unequal-mag zero density",Fraction(int(zu.max()),2**s), V[~eq][i])
