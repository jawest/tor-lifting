"""Exhaustive F2 branch comparison and independent F3 sign controls."""
from itertools import product
def lifts(m):
    # Every feasible quadruple of jet rows F,G and columns U,V, projected
    # from precision m. Pair kernels retain a common F and U at length m.
    n=1<<m
    p=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            p[a][b]=((p[a][b>>1]<<1)^(a if b&1 else 0))&(n-1)
    rows=list(product(range(n),repeat=2))
    ker={(a,b):[(x,y) for x,y in rows if p[a][x]==p[b][y]] for a,b in rows}
    def jet(w):return (w[0]&3,w[1]&3)
    red={f:set(map(jet,U)) for f,U in ker.items()}
    common=set()
    for f in rows:
        for u in ker[f]:
            common.update((jet(f),g,jet(u),v) for g in red[u] for v in red[f])
    # Both projected stars. Each is a two-product test.
    fu_v={(f,u,v) for f,g,u,v in common}
    fg_u={(f,g,u) for f,g,u,v in common}
    stars={(f,g,u,v) for f,u,v in fu_v for g in product(range(4),repeat=2) if (f,g,u) in fg_u}
    print("F2 N=2 M=%d joint=%d both-stars=%d"%(m,len(common),len(stars)))
    assert common<=stars
    return common,stars
j2,b2=lifts(2)
j3,b3=lifts(3)
j4,b4=lifts(4)
assert j2==b2 and b4==b3 and j4<j3<=b4
trap=((2,0),(1,2),(0,2),(0,1))
assert trap in j3-j4
print("Pass both stars, fail joint at M=4:",len(b4-j4))
print("Survive M=3 and fail M=4:",len(j3-j4))
# F3, N=4, a=b=3, c=1,2,3. Direct representatives.
def plus(p,q):return [(x+y)%3 for x,y in zip(p,q)]
def mul(p,q):
    return [sum(p[i]*q[d-i] for i in range(d+1))%3 for d in range(13)]
def dot(x,y):return plus(mul(x[0],y[0]),mul(x[1],y[1]))
def T(n,b=1):return [b%3 if d==n else 0 for d in range(13)]
O=T(0,0)
for c in (1,2,3):
    F=(T(3),O);G=(T(0),T(c,-1));U=(T(3+c),T(3));V=(O,T(0))
    assert dot(F,U)==T(6+c) and dot(G,U)==O and dot(F,V)==O
    assert dot(G,V)==T(c,-1) and dot((T(3),T(3+c,-1)),U)==O
    assert dot((T(0),T(c)),U)==T(3+c,2)
    print("F3 N=4 a=b=3 c=%d: FU=T^%d, GV=-T^%d, wrong GU=2T^%d"%(c,6+c,c,3+c))
print("All checks passed.")

