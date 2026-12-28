"""Signed, exact product checks over k(t), self-contained Python 3."""
from collections import Counter
def add(*args):
    z={}
    for p in args:
        for i,c in p.items(): z[i]=plus(z.get(i,0),c)
    return {i:c for i,c in z.items() if c}
def plus(c,b):return (b^c) if q==4 else (b+c)%q
def neg(c):return c if q==4 else (-c)%q
def mulc(a,b):
    if q!=4:return (a*b)%q
    c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return c^7 if c&4 else c
def mul(p,r):
    return add(*({i+j:mulc(c,b) for i,c in p.items()} for j,b in r.items()))
def T(d,c=1):return {d:c} if c else {}
from itertools import product

def divide(n,d):
    assert d
    n=n.copy();r={}
    b=max(d); c=next(j for j in range(1,q) if mulc(j,d[b])==1)
    while n and max(n)>=b:
        h=max(n)-b;v=mulc(n[h+b],c)
        r[h]=v
        for i,x in d.items():
            z=plus(n.get(i+h,0),neg(mulc(x,v)))
            if z:n[i+h]=z
            else:n.pop(i+h,None)
    return r,n
def reducepair(n,d):
    if not n:return {},T(0)
    if d==T(0):return n,d
    a,b=n,d
    while b:a,b=b,divide(a,b)[1]
    n,r=divide(n,a);assert not r
    d,r=divide(d,a);assert not r
    c=next(j for j in range(1,q) if mulc(j,d[max(d)])==1)
    return mul(n,T(0,c)),mul(d,T(0,c))

class Rat:
    def __init__(self,n,d=None):
        assert d is None or d
        self.n,self.d=reducepair(n,T(0) if d is None else d)
    def __add__(a,b):
        if not a.n:return b
        if not b.n:return a
        if a.d==b.d:return Rat(add(a.n,b.n),a.d)
        return Rat(add(mul(a.n,b.d),mul(a.d,b.n)),mul(a.d,b.d))
    def __neg__(a):return Rat({i:neg(x) for i,x in a.n.items()},a.d)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        if not a.n or not b.n:return O
        if a.n==a.d:return b
        if b.n==b.d:return a
        return Rat(mul(a.n,b.n),mul(a.d,b.d))
    def __truediv__(a,b):
        assert b.n
        return Rat(mul(a.n,b.d),mul(a.d,b.n))
    def __eq__(a,b):return mul(a.n,b.d)==mul(a.d,b.n)
    def v(a):return min(a.n)-min(a.d) if a.n else 10**6
def t(i,c=1):return Rat(T(i,c))
O=Rat({});I=t(0)
def va(*L):return tuple(sum(v,O) for v in zip(*L))
def sc(a,v):return tuple(a*x for x in v)
def sub(u,v):return va(u,sc(-I,v))
def dot(u,v):return sum((a*b for a,b in zip(u,v)),O)
def mv(A,v):return va(*(sc(a,z) for a,z in zip(v,A)))
def v(u):return min((x.v() for x in u),default=10**6)
def pole(u):return max(0,-v(u))
def mulprod(X,B,P,w):return [va(mv(X,b),sc(z,u)) for b,z,u in zip(B,w,P)]
ff=(I,O);gg=(O,I);zz=(O,O)
def row(A,i):return tuple(z[i] for z in A)
def inv(Z2,Z3):
    a,b=Z2;c,d=Z3;det=a*d-b*c
    return (d/det,-c/det),(-b/det,a/det)
def outer(v,J):return [sc(x,v) for x in J]
def trans2(A,B):return [va(a,b) for a,b in zip(A,B)]
def assert_jets(old,new):
    for X,Y in zip(old[:3]+[old[3:][0:1]],new[:3]+[new[3:][0:1]]):
        for a,b in zip(X,Y):
            assert v(sub(a,b))>=N and v(b)>=0
# Second coefficient engine. Clear every denominator by dense convolution,
# independent of the sparse quotient arithmetic in the solver.
def dense(a):
    if not a:return 0,[0]
    return min(a),[a.get(j,0) for j in range(min(a),max(a)+1)]
def times(x,y):
    if q==4:return 1+(x+y-2)%3 if x*y else 0
    return x*y%q
def acc(x,y):return x^y if q==4 else (x+y)%q
def conv(A,B):
    l,a=A;r,b=B
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:z[i+j]=acc(z[i+j],times(x,y))
    return l+r,z
def independent(X,B,P,w,G):
    for i in range(4):
        for j in range(3):
            terms=[(X[c][j],B[i][c]) for c in range(3)]+[(P[i][j],w[i]),(G[i][j],t(0,neg(1)))]
            ds=[conv(dense(a.d),dense(b.d)) for a,b in terms]
            s={}
            for k,(a,b) in enumerate(terms):
                z=conv(dense(a.n),dense(b.n))
                for u,d in enumerate(ds):
                    if k!=u:z=conv(z,d)
                start,coeffs=z
                for r,x in enumerate(coeffs):
                    s[start+r]=acc(s.get(start+r,0),x)
            assert not any(s.values())


e=(I,O,O);f=(O,I,O);g=(O,O,I);o=(O,O,O)
stats=Counter()
def test(old,new,G,M):
    assert min(v(sub(x,y)) for x,y in zip(mulprod(*old),G))==M
    assert_jets(old,new)
    assert mulprod(*new)==G
    independent(*new,G)
def unit(n,i):
    return tuple(I if j==i else O for j in range(n))
def flat(A): return tuple(y for x in A for y in x)
def lead(A):
    h=A.v()
    return next(j for j in range(q) if mulc(j,A.d[min(A.d)])==A.n[min(A.n)])
def smith(cols,b,k):
    # DVR Gaussian elimination, stopping on entries in t^k.
    assert v(b)>=k
    n=len(cols); x=(O,)*n
    data=[(a,unit(n,i)) for i,a in enumerate(cols)]
    m=0; piv=[]
    while data:
        h=min(v(a) for a,_ in data)
        if h>=k:break
        l=next(l for l,(a,_) in enumerate(data) if v(a)==h)
        a,r=data.pop(l)
        i=next(i for i,c in enumerate(a) if c.v()==h)
        piv.append(i)
        if b[i].n:
            X=b[i]/a[i]
            x=va(x,sc(X,r));b=sub(b,sc(X,a))
        data=[(sub(u,sc(u[i]/a[i],a)),sub(w,sc(u[i]/a[i],r))) if u[i].n else (u,w) for u,w in data]
        m+=1
    assert v(x)>0 and v(b)>=k
    if m==len(b):assert not any(c.n for c in b)
    for u,y in data:
        assert v(y)==0 and mv(cols,y)==u and v(u)>=k
    return piv,x,[y for _,y in data]
def rad(X,B,P,w,G):
    return [sub(u,y) for u,y in zip(G,mulprod(X,B,P,w))]
def simple(X,B,P,w,G):
    stats["fixed-block finish"]+=1
    E=rad(X,B,P,w,G);assert v(flat(E))>=M
    b=[*B];p=[*P];s=[*w]
    j=min((1,2),key=lambda j:v(X[j]));lam=v(X[j]);assert lam<=J
    i=min((1,2),key=lambda i:X[j][i].v());k=3-i
    def proj(z):return z[k]-X[j][k]*z[i]/X[j][i]
    for m in range(4):
        y=proj(E[m]);u=proj(P[m]);d=N+max(a,lam)
        if w[m].v()<=d:p[m]=va(P[m],sc(y/w[m],unit(3,k)))
        elif u.v()<N:s[m]=w[m]+y/u
        else:
            p[m]=va(P[m],sc(t(N)-u,unit(3,k)))
            s[m]=(w[m]*u+y)/t(N)
        err=va(E[m],sc(w[m],P[m]),sc(-s[m],p[m]))
        assert proj(err)==O
        b[m]=va(B[m],sc(err[0]/t(a),e),sc(err[i]/X[j][i],unit(3,j)))
    return [X,b,p,s]

def weights(active):
    if not active or v(flat(active))>=N:return (ff,gg),(0,0)
    u=min(active,key=v)
    i=0 if u[0].v()==v(u) else 1
    y=unit(2,i);z=sub(unit(2,1-i),sc(u[1-i]/u[i],y))
    h=tuple(max(0,N-min(dot(w,d).v() for d in active)) for w in (y,z))
    assert sum(j>0 for j in h)<=len(active)
    return (y,z),h
def coord(U,y):
    i=0 if U[0].v()<=U[1].v() else 1
    return y[i],y[1-i]-y[i]*U[1-i]/U[i]
def finish_top(X,B,P,w,G,first):
    b=[((G[i][0]-w[i]*P[i][0])/t(a),)+B[i][1:] for i in range(4)]
    out=[X,b,P,w]
    assert_jets(first,out)
    assert v(flat(rad(*out,G)))>=M
    return out
def solve(X,B,P,w,G,depth=0):
    first=[X,B,P,w]
    assert depth<=5 and v(flat(rad(*first,G)))>=M
    if v(flat(X[1:]))<=J:return simple(X,B,P,w,G)
    w=w.copy(); P=P.copy()
    for i in range(4):
        if w[i].v()>J and v(P[i][1:])>=N:
            P[i]=(P[i][0],)+sc(w[i]/t(J),P[i][1:])
            w[i]=t(J)
            stats["preactivated"]+=1
    X,B,P,w=finish_top(X,B,P,w,G,first)
    E=rad(X,B,P,w,G)
    A=[i for i in range(4) if w[i].v()<=J]
    R=[i for i in range(4) if i not in A];m=len(R)
    D=[p[1:] for p in B];U=[p[1:] for p in P]
    if not m:
        stats["all active"]+=1
        return [X,B,[va(p,sc(I/s,r)) for p,s,r in zip(P,w,E)],w]
    F,h=weights([D[i] for i in A])
    S=[sc(t(k),y) for y,k in zip(F,h)]
    def DZ(x):
        return [va(*(sc(S[j][k],x[2*j:2*j+2]) for j in range(2))) for k in range(2)]
    W=[sc(I/t(J),x[1:]) for x in X[1:]]
    def lin(x):
        Y=DZ(x)
        return flat([coord(U[i],va(mv(Y,D[i]),sc(x[k+4],U[i]))) for k,i in enumerate(R)])
    cols=[lin(unit(4+m,j)) for j in range(4+m)]
    rhs=flat([coord(U[i],sc(I/t(J),E[i][1:])) for i in R])
    piv,part,free=smith(cols,rhs,2*N)
    miss=[i for i in range(2*m) if i not in piv]
    delta=len(miss)
    assert all(i%2==1 for i in miss)
    def apply(x):
        Y=DZ(x); H=[X[0]]+[va(u,(O,)+sc(t(J),y)) for u,y in zip(X[1:],Y)]
        ps=P.copy();ws=w.copy()
        for i in A:
            y=sub(E[i][1:],sc(t(J),mv(Y,D[i])))
            assert v(y)>=N+w[i].v()
            ps[i]=va(P[i],(O,)+sc(I/w[i],y))
        for k,i in enumerate(R):ws[i]=w[i]+t(J)*x[4+k]
        return finish_top(H,B,ps,ws,G,first)
    if delta==0:
        stats["surjective"]+=1
        out=apply(part)
        assert mulprod(*out)==G
        return out
    for x in free:
        if v(flat(DZ(x)))==0 or v(x[4:])==0:
            stats["primitive block" if v(flat(DZ(x)))==0 else "new active"]+=1
            return solve(*apply(x),G,depth+1)
    assert 4-m+delta==len(free)<=2*sum(c>0 for c in h)<=2*min(2,4-m)
    gaps=[R[j//2] for j in miss]
    assert (m,delta) in ((3,1),(2,1),(2,2),(1,1))
    stats["residual m=%d delta=%d"%(m,delta)]+=1
    if q==2:stats["binary m=%d delta=%d"%(m,delta)]+=1
    dual=inv(*F) # rows of inverse of matrix with columns F
    assert all(dot(F[r],dual[j])==unit(2,r)[j] for r in range(2) for j in range(2))
    pick=None;count=0
    for cf in product(range(q),repeat=len(free)):
        x=part
        for c,z in zip(cf,free):
            if c:x=va(x,sc(t(0,c),z))
        WW=trans2(W,DZ(x))
        if all(any(coord(U[i],mv(WW,dual[j]))[1].v()<=h[j] for j in range(2) if h[j]>0) for i in gaps):
            count+=1
            if pick is None:pick=x
        if q>2 and pick is not None:break
    if q==2:assert 2*count>=2**len(free)
    assert pick is not None
    Y,b,p,s=apply(pick)
    WW=[sc(I/t(J),x[1:]) for x in Y[1:]]
    for i,r in enumerate(rad(Y,b,p,s,G)):
        if i not in gaps:
            assert r==o
            continue
        c,d=coord(U[i],sc(I/t(J),r[1:]))
        assert c==O and d.v()>=2*N
        j=next(j for j in range(2) if h[j]>0 and coord(U[i],mv(WW,dual[j]))[1].v()<=h[j])
        x,y=coord(U[i],mv(WW,dual[j]))
        step=d/y
        b[i]=va(b[i],(O,)+sc(step,dual[j]))
        s[i]=s[i]-t(J)*step*x/coord(U[i],U[i])[0]
        if step.v()==N:stats["tight input"]+=1
    return finish_top(Y,b,p,s,G,first)
import random
rng=random.Random(41407)
def run(X,B,P,w,E,universal=True):
    global J,M
    J=2*N-1 if universal else N+max([0]+[a-x[0].v() for x in P])
    M=2*N+J
    first=[X,B,P,w]
    G=[va(y,sc(t(M),z)) for y,z in zip(mulprod(*first),E)]
    out=solve(*first,G)
    test(first,out,G,M)
    stats["F"+str(q)]+=1
    if J<2*N-1:stats["adaptive"]+=1
def gap(m,defect,scale):
    X=[sc(t(a),e),sc(t(2*N),f),o]
    if m==3:D=[zz,gg,gg,ff]
    if m==2:D=[zz,zz if defect==2 else ff,ff,gg]
    if m==1:D=[zz,ff,gg,ff]
    def turn(x):
        y,z=x
        return y+scale*z,z
    b=[(O,)+turn(u) for u in D]
    P=[va(e,f),f,g,e]
    w=[O]*m+[t(2*N-1)]*(4-m)
    E=[sc((I+scale*t(1))/(I+t(2)),g),sc(-scale,g),f,va(e,g)]
    key="residual m=%d delta=%d"%(m,defect)
    was=stats[key]
    run(X,b,P,w,E)
    assert stats[key]==was+1
    # At label zero, even changing its full input cannot rescue this
    # error if X is frozen. Its f equation forces v0' into t^(3N).
    assert P[0][1]==I and P[0][2]==O and b[0]==o and w[0]==O and E[0][2].v()==0
    stats["frozen obstruction"]+=1
def randomcase(j):
    rr=rng.randrange
    def r(k):return t(k,rr(q))+t(k+1,rr(q))
    def small():return r(rr(N+1))
    s=rr(2*N-1,2*N+2)
    X=[sc(t(a),e)]+[(O,r(s),r(s)) for _ in range(2)]
    B=[(small(),small(),small()) for _ in range(4)]
    P=[(small(),small(),small()) for _ in range(4)]
    w=[r(rr(4*N)) for _ in range(4)]
    if j==0:w=[O]*4
    if j==1:
        w[0]=O
        P[0]=(O,r(N),r(N))
    E=[(r(0),r(0),r(0)) for _ in range(4)]
    E[0]=(E[0][0],E[0][1],t(0,rr(1,q)))
    run(X,B,P,w,E,j%2==0)
assert __debug__
for q in (2,3,4,5):
    for N in (1,2,3,5,8):
        a=N-1
        for m,d in ((3,1),(2,1),(2,2),(1,1)):
            for z in (I,-I+t(1)):
                gap(m,d,z)
        for a in sorted(set((0,N-1))):
            for j in range(6):randomcase(j)
    print("OK",q,stats["F"+str(q)],flush=True)
print("Fields 2,3,4,5. N=1,2,3,5,8. Exact polynomial cross-products and original factor jets.")
for key in sorted(stats):print(key,stats[key])
# Independent residue count. F2 weighted column residues as two packed
# two-bit vectors. Test all hyperplanes and all nonzero binary normals.
def dp(x,y):return bin(x&y).count("1")%2
counts=Counter()
for b in (1,2):
    space=range(4**b)
    for linear in ([0] if b==1 else list(space)):
        S=[x for x in space if not dp(linear,x)]
        for d in ([1,2] if b==2 and not linear else [1]):
            for normals in product(range(1,4),repeat=d):
                values=[[sum(dp(n,x>>(2*i)&3)<<i for i in range(b)) for n in normals] for x in S]
                for forbidden in product(range(2**b),repeat=d):
                    good=sum(all(u!=v for u,v in zip(z,forbidden)) for z in values)
                    assert good*2>=len(S)
                    counts["tests"]+=1
                    if len(S)==good*2:counts["tight"]+=1
print("Exhaustive F2 projected avoidance",dict(counts))
