"""SparseAllFields. Exact Laurent-polynomial identities with no external packages."""
from itertools import product

def plus(a,b): return a^b if q==4 else (a+b)%q
def times(a,b):
    if q!=4: return a*b%q
    x=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return x^7 if x&4 else x   # omega^2 + omega + 1
def neg(a): return a if q==4 else (-a)%q
def add(*args):
    d={}
    for arg in args:
        for e,a in arg.items(): d[e]=plus(d.get(e,0),a)
    return {e:a for e,a in d.items() if a}
def minus(d): return {e:neg(x) for e,x in d.items()}
def diff(a,b): return add(a,minus(b))
def mul(d,f):
    return add(*({a+b:times(x,y)} for a,x in d.items() for b,y in f.items()))
def T(e,a=1): return {e:a} if a else {}
def val(d): return min(d,default=10**6)
def scale(a,x): return [mul(a,b) for b in x]
def vs(*args): return [add(*l) for l in zip(*args)]
def sub(a,b): return [diff(x,y) for x,y in zip(a,b)]
def mv(A,x): return vs(*(scale(a,y) for a,y in zip(x,A)))
def pair(a,b): return add(*(mul(x,y) for x,y in zip(a,b)))
def order(A): return min(val(y) for x in A for y in x)
def check(A,B): assert order([sub(x,y) for x,y in zip(A,B)])>=N

def replay(mode,m,lam):
    z={}; o=T(0); t=T(1); tm=T(m)
    e=[o,z,z]; g=[z,o,z]; h=[z,z,o]; zero=[z,z,z]
    S=[e,g,vs(e,g,scale(tm,h))]
    rows=[sub(h,scale(tm,e)),sub(h,scale(tm,g)),h]
    signs=[minus(o),minus(o),o]
    for l,row in enumerate(rows):
        assert [pair(row,v) for v in S]==scale(mul(signs[l],tm),[e,g,h][l])
    X=[zero,zero,scale(T(N),h)]
    if mode=='singleton':
        U=[e,scale(t,h),scale(diff(t,T(2)),h),e]
        offsets=[t,z,z]
        xi=scale(diff(o,t),h)
        theta=[mul(T(-1),diff(o,t)),z,z]
        signal=1
        error=mul(T(3*N,lam),diff(o,t))
        # The maximal direction P=(1,-1,0)/t gives A=J=t.
        assert diff(o,mul(diff(t,T(2)),T(-1)))==t
        assert mul(mul(t,T(-1)),t)==t
        assert (not plus(1,1))==(q==2 or q==4)
        assert any(plus(1,a) for a in range(1,q))==(q>2)
    if mode=='offset':
        U=[e,h,e,e]
        offsets=[diff(o,t),z,z]
        xi=scale(t,h)
        theta=[t,T(-1),minus(T(-1))]
        signal=2
        error=T(3*N,lam)
    if mode=='resonance':
        U=[e,scale(t,h),zero,e]
        offsets=[tm,z,z]
        X[1]=scale(minus(T(N+m)),h)
        xi=vs(e,scale(tm,h))
        theta=[T(-1),T(-m),z]
        signal=2
        error=T(3*N,lam)
        # x_i=tm(1-p1+p2), l=1. p=0 and alpha=1/t would force 0*w=tm.
        assert not diff(o,mul(t,T(-1))) and tm
        assert not add(tm,minus(tm))
    def kernel(F): return [o]+[mul(T(N-m),mul(a,b)) for a,b in zip(signs,F)]
    def right(c): return [scale(minus(o),mv(S,c[1:]))]+S
    B=right(kernel(offsets))
    G=[mv(X,x) for x in B]
    G[0]=vs(G[0],scale(error,g))
    assert order([sub(w,mv(X,b)) for w,b in zip(G,B)])==3*N
    F=[add(a,pair(r,xi)) for a,r in zip(offsets,rows)]
    c=kernel(F); Bn=right(c)
    assert sub(Bn[0],B[0])==scale(minus(T(N)),xi)
    vn=[z]+[mul(T(N+m),mul(a,b)) for a,b in zip(signs,theta)]
    Un=U[:]
    delta=T(N+1 if mode=='singleton' else N,lam)
    assert mul(mul(vn[signal],c[signal]),delta)==error
    Un[signal]=vs(Un[signal],scale(delta,g))
    W=[sub(w,scale(v,u)) for w,v,u in zip(G,vn,Un)]
    assert mv(W,c)==zero
    Xn=[W[1],W[2],scale(T(-m),sub(W[3],vs(W[1],W[2])))]
    for a,b in ((X,Xn),(B,Bn),(U,Un),([[z]*4],[vn])): check(a,b)
    for w,v,u,b in zip(G,vn,Un,Bn): assert vs(mv(Xn,b),scale(v,u))==w
    assert vs(mv(Xn,Bn[signal]),scale(vn[signal],U[signal]))!=G[signal]
    if q==3:
        bad=sub(U[signal],scale(delta,g))
        assert vs(mv(Xn,Bn[signal]),scale(vn[signal],bad))!=G[signal]
    if q==4 and lam==2: assert 2 in delta.values()
def binary_partition():
    hits=0
    for d in product(range(2),repeat=12):
        a,b,c,l=[d[i:i+3] for i in range(0,12,3)]
        if any(sum(x)%2 for x in (b,c,l)): continue
        if any(sum(u*v for u,v in zip(a,x))%2 for x in (b,c)): continue
        if not sum(u*v for u,v in zip(a,l))%2: continue
        assert any(x and not y and not w for x,y,w in zip(l,b,c))
        hits+=1
    print('binary cancellation triples',hits)
binary_partition()
for q in (2,3,4):
    hits=0
    for N in range(3,8):
        for m in range(2,N+1):
            for lam in range(1,q):
                for mode in ('singleton','offset','resonance'):
                    replay(mode,m,lam)
                    hits+=1
    print('field',q,'exact lifts incl. failed omitted correction',hits)
for q in (2,3,4):
    rank=[0]*4
    for u in product(range(q),repeat=3):
        if not any(u): continue
        for v in product(range(q),repeat=3):
            if not any(v): continue
            dep=all(times(u[i],v[j])==times(u[j],v[i]) for i in range(3) for j in range(i))
            prop=any(all(times(c,x)==y for x,y in zip(u,v)) for c in range(1,q))
            assert dep==prop
            rank[int(dep)]+=1
    print('field',q,'independent/proportional',rank[:2])
