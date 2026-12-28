"""SparseChargeBarrier replay. Python 3. No packages.
1. Independent exact polynomial products for witnesses and alternate arcs.
2. Truncated arithmetic for moving lifted bases. Every test point is forced
   to satisfy all entries except the one being measured, which is then read.
The exhaustive part is over leading coefficients. Tail tests are sampled.
"""
from collections import Counter
from random import Random
rng=Random(4519917)
counts=Counter()
def plus(a,b):
    return a^b if q==4 else (a+b)%q
def neg(a):
    return a if q==4 else -a%q
def times(a,b):
    if q!=4:return a*b%q
    c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return c^7 if c&4 else c
def field_image(x):
    return neg(times(x,plus(1,x)))

# Sparse exact polynomial engine. Exponents are never truncated.
def mon(i,c=1):return {i:c} if c else {}
def add(*args):
    u={}
    for b in args:
        for i,c in b.items():u[i]=plus(u.get(i,0),c)
    return {i:c for i,c in u.items() if c}
def minus(p):return {i:neg(c) for i,c in p.items()}
def mul(x,y):return add(*({i+j:times(a,b) for j,b in y.items()} for i,a in x.items()))
def shift(y,i):
    z={j+i:c for j,c in y.items()}
    assert all(j>=0 for j in z)
    return z
def order(a):return min(a,default=9999)
def polyproduct(X,B,U,V):
    return [[add(mul(U[i][r],V[i]),*[mul(X[j][r],B[i][j]) for j in range(3)]) for r in range(3)] for i in range(4)]
def flatten(M):
    for x in M:
        if isinstance(x,dict):yield x
        else:yield from flatten(x)
def jets(old,new):
    l=list(flatten(old));r=list(flatten(new))
    assert len(l)==len(r)==37
    assert min(order(add(x,minus(y))) for x,y in zip(l,r))>=N
def exact_cases():
    a=N-1;P=2*a-u;J=P+2*a
    zero={};one=mon(0);Z=[zero]*3
    X=[[mon(a),zero,zero],Z,Z]
    B=[[zero,minus(one),minus(mon(u))],[zero,one,zero],[mon(a-u),zero,one],[minus(mon(P)),zero,minus(mon(a))]]
    U=[[one,one,zero],[zero,one,zero],[zero,one,mon(a)],[one,one,zero]]
    G=[Z,Z,[mon(P),zero,zero],[minus(mon(P+a)),zero,zero]]
    old=[X,B,U,[zero]*4]
    assert polyproduct(*old)==G
    for exp in (J-1,J):
        y=mon(exp)
        assert order(add(polyproduct(*old)[3][2],minus(y)))==exp
        counts['witness']+=1
    # Unit pivots are never used. x is the coefficient of M/t^a.
    for x in range(1,q):
        M=mon(a,x)
        w3=minus(shift(M,P-a));w2=minus(shift(w3,u));w4=minus(shift(w3,a))
        X1=[[mon(a),zero,shift(M,a)],[zero,minus(w2),zero],[zero,minus(w3),zero]]
        B1=B[:3]+[[add(minus(mon(P)),minus(shift(w4,-a))),zero,minus(mon(a))]]
        for higher in (zero,add(mon(N),mon(2*N+1,x))):
            U1=U[:3]+[[one,one,higher]]
            new=[X1,B1,U1,[zero,w2,w3,w4]]
            jets(old,new)
            Y=add(mon(J,field_image(x)),mul(w4,higher))
            assert polyproduct(*new)==G[:3]+[[minus(mon(P+a)),zero,Y]]
            counts['arc']+=1
            if q in (3,5,7) and higher==zero:
                assert polyproduct(*new)[3][2]!=mon(J,times(x,plus(1,neg(x))))
    # Change the singleton charge to the common value. Exact lift of the
    # former forbidden digit. Add a common shear to all four charges.
    for common in range(q):
        U0=U[:3]+[[zero,one,zero]]
        U0=[[add(w[0],mon(0,common)),w[1],w[2]] for w in U0]
        M=minus(mon(a-1))
        w3=minus(shift(M,P-a));w2=minus(shift(w3,u));w4=minus(shift(w3,a))
        X1=[[mon(a),zero,shift(M,a)],[minus(mul(mon(0,common),w2)),minus(w2),zero],
            [minus(mul(mon(0,common),w3)),minus(w3),zero]]
        new=[X1,B,U0,[zero,w2,w3,w4]]
        jets([X,B,U0,[zero]*4],new)
        assert polyproduct(*new)==G[:3]+[[minus(mon(P+a)),zero,mon(J-1)]]
        counts['charge_switch']+=1

# Dense truncated series. Division with a valuation is used only after
# checking divisibility and the resulting product.
class R:
    def __init__(self,a=()):
        a=list(a)
        self.a=a[:L]+[0]*max(0,L-len(a))
    def val(self):return next((i for i,x in enumerate(self.a) if x),L)
    def __add__(x,y):return R(plus(a,b) for a,b in zip(x.a,y.a))
    def __neg__(x):return R(map(neg,x.a))
    def __sub__(x,y):return x+-y
    def __mul__(x,y):
        z=[0]*L
        for i,a in enumerate(x.a):
            if a:
                for j,b in enumerate(y.a[:L-i]):
                    if b:z[i+j]=plus(z[i+j],table[a][b])
        return R(z)
    def __pow__(x,d):
        if d==0:return I
        if d==1:return x
        y=x**(d//2)
        return y*y if d%2==0 else y*y*x
    def __truediv__(x,y):
        d=y.val()
        assert d<L and x.val()>=d
        inv=next(a for a in range(q) if table[a][y.a[d]]==1)
        z=x.a[d:]
        for i in range(L-d):
            c=z[i]=table[inv][z[i]]
            if c:
                for j,b in enumerate(y.a[d+1:L-i],1):
                    if b:z[i+j]=plus(z[i+j],neg(table[c][b]))
        v=R(z)
        assert (v*y-x).val()==L
        return v
def T(i,c=1):return R([0]*i+[c])
def tail(d=0):return R([0]*d+[rng.randrange(q) for _ in range(L-d)])
def solve(a,b,c,d,e,f):
    det=a*d-b*c
    assert a.val()==0
    y=(a*f-c*e)/det
    x=(e-b*y)/a
    assert (a*x+b*y-e).val()==L and (c*x+d*y-f).val()==L
    return x,y
def forced(h,c):
    a=N-1;P=2*a-u;J=P+2*a
    z=T(1)+tail(N)
    G3=z**P; G4=-(z**(P+a))
    # First full column, arbitrary lifted relation plane, arbitrary private tails
    pivot=T(a)+tail(N)
    S=tail(1); M=T(h,c)+tail(h+1)
    X0=[pivot,pivot*S,pivot*M]
    D2=[I+tail(N),tail(N)];D3=[tail(N),I+tail(N)]
    D1=[-I+tail(N),-T(u)+tail(N)];D4=[tail(N),-T(a)+tail(N)]
    def rel(D):return solve(D2[0],D3[0],D2[1],D3[1],-D[0],-D[1])
    l2,l3=rel(D1); e2,e3=rel(D4)
    U=[[w+tail(N) for w in col] for col in [[I,I,O],[O,I,O],[O,I,T(a)],[I,I,O]]]
    f=[b-S*p for p,b,g in U];g=[v-M*p for p,b,v in U]
    v1=tail(2*N-1)
    v2,v3=solve(l2*f[1],l3*f[2],l2*g[1],l3*g[2],-l3*S*G3-f[0]*v1,-l3*M*G3-g[0]*v1)
    v4=(-S*(G4+e3*G3)-e2*f[1]*v2-e3*f[2]*v3)/f[3]
    V=[v1,v2,v3,v4]
    Y=M*(G4+e3*G3)+e2*g[1]*v2+e3*g[2]*v3+g[3]*v4
    # Reconstruct the unused full columns and *all* top inputs, then multiply
    # the original 3 by 4 equations directly, without projections.
    b2=tail(N); b3=T(a-u)+tail(N)
    cols=[[],[]]
    for i in range(3):
        w2=-X0[i]*b2-U[1][i]*v2
        w3=(G3 if i==0 else O)-X0[i]*b3-U[2][i]*v3
        c2,c3=solve(D2[0],D2[1],D3[0],D3[1],w2,w3)
        cols[0].append(c2);cols[1].append(c3)
    def undo(D,v,p,G):return (G-v*p-cols[0][0]*D[0]-cols[1][0]*D[1])/pivot
    b1=undo(D1,v1,U[0][0],O);b4=undo(D4,v4,U[3][0],G4)
    assert min(b1.val(),b4.val(),*[i.val() for col in cols for i in col],*[w.val() for w in V])>=N
    target=[[O]*3,[O]*3,[G3,O,O],[G4,O,Y]]
    for i,(b,d) in enumerate(zip((b1,b2,b3,b4),(D1,D2,D3,D4))):
        for j in range(3):
            full=X0[j]*b+cols[0][j]*d[0]+cols[1][j]*d[1]+U[i][j]*V[i]
            assert (full-target[i][j]).val()==L
    delta=min(a,h)
    assert (Y+T(P)*M*(M+T(a))).val()>=P+2*delta+1
    if h<a:
        assert Y.val()==P+2*h and Y.a[P+2*h]==neg(times(c,c))
    else:
        assert Y.val()>=J and Y.a[J]==field_image(c if h==a else 0)
    assert Y.val()!=J-1
    counts['moving']+=1
for q in (2,3,4,5,7):
    table=[[times(i,j) for j in range(q)] for i in range(q)]
    image={field_image(i) for i in range(q)}
    if q==2:assert image=={0}
    assert len(image)<q
    counts.clear()
    for N in (5,6,8,11):
        for u in sorted({0,1,N-4}):
            exact_cases()
            L=6*N
            O=R(); I=T(0)
            for h in range(1+u,N+1):
                for c in range(1,q):forced(h,c)
    print('field',q,'boundary image',sorted(image),'forbidden',sorted(set(range(q))-image),dict(counts),flush=True)
