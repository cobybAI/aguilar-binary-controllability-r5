import subprocess, numpy as np, sympy as sp, itertools
x=sp.symbols('x')
for line in subprocess.run(['nauty-geng','-c','-q','6'],capture_output=True,text=True).stdout.split():
    import networkx as nx
    G=nx.from_graph6_bytes(line.encode()); A=sp.Matrix(nx.to_numpy_array(G,nodelist=range(6)).astype(int))
    ch=A.charpoly(x).as_expr()
    if sp.degree(sp.gcd(ch,sp.diff(ch,x)),x)>0: continue
    fl=sp.factor_list(ch)[1]
    if len(fl)!=5: continue
    ok1=sp.Matrix.hstack(*[A**k*sp.ones(6,1) for k in range(6)]).det()
    bs=[b for b in itertools.product([0,1],repeat=6) if any(b) and sp.Matrix.hstack(*[A**k*sp.Matrix(b) for k in range(6)]).det()!=0]
    print(line, sorted(G.edges()), [f for f,_ in fl], "det K(1)=",ok1, "#controlling binary b:",len(bs), "e.g.",bs[0])
