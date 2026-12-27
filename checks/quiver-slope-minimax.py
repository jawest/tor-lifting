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
# Independent minimax prediction at length 2 on every quadruple, including
# both pivot choices and invisible vectors. Incoming U,V, outgoing F,G.
def normal(x,y):
    if x==y==0:return 2,None
    a=0 if (x|y)&1 else 1
    x>>=a;y>>=a
    infinity=not x&1
    if infinity:x,y=y,x
    # Over F2[T]/T^2 the inverse of the odd polynomial x equals x.
    b=(y^((y<<1) if x&2 else 0))&3
    return a,tuple((infinity,(b>>d)&1) for d in range(2-a))
norm={u:normal(*u) for u in product(range(4),repeat=2)}
def cutoff(f,g,u,v):
    z=[norm[f[::-1]],norm[g[::-1]],norm[u],norm[v]]
    a=[x[0] for x in z];b=[x[1] for x in z]
    w=[[99]*4 for _ in range(4)]
    for i,j in [(0,2),(0,3),(1,2)]:
        if max(a[i],a[j])<2:w[i][j]=w[j][i]=a[i]+a[j]
    for k in range(4):
        for i in range(4):
            for j in range(4):
                w[i][j]=min(w[i][j],max(w[i][k],w[k][j]))
    return min((d+w[i][j] for i in range(4) for j in range(i) if w[i][j]<99
        for d in range(2-max(a[i],a[j])) if b[i][d]!=b[j][d]),default=99)
caps={x:cutoff(*x) for x in product(norm,repeat=4)}
for m,actual in enumerate((j2,j3,j4),2):
    predicted={x for x,h in caps.items() if h>=m}
    assert predicted==actual
    print("Minimax vs direct projected solutions M=%d, inputs=%d, disagreements=0"%(m,len(caps)))
assert cutoff((1,0),(0,1),(0,0),(0,1))==99
# Check all three F2 residue directions occur on a feasible length-2 jet.
assert ((2,0),(0,2),(2,2),(2,2)) in j2-j3
# F3 signed matrix orientation check.
def plus(p,q):return [(x+y)%3 for x,y in zip(p,q)]
def mul(p,q):
    return [sum(p[i]*q[d-i] for i in range(d+1))%3 for d in range(13)]
def dot(x,y):return plus(mul(x[0],y[0]),mul(x[1],y[1]))
def T(n,b=1):return [b%3 if d==n else 0 for d in range(13)]
O=T(0,0)
F=(O,T(3));G=(T(3,-1),T(0));U=(T(3),T(6));V=(T(0),O)
assert dot(F,U)==T(9) and dot(G,U)==O and dot(F,V)==O
assert dot(G,V)==T(3,-1) and dot((T(3),T(0)),U)==T(6,2)
print("F3 N=4, FU=T^9 GV=-T^3 GU=FV=0, reversed sign GU=2T^6")
print("All checks passed.")
