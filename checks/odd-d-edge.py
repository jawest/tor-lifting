"""Direct raw-chain test. Arithmetic is k[T]/T^N, k a prime field."""
import random
rng=random.Random(6523)
def test(p,n,m,a,b,e=None,c=None):
    def mons(j,v=1): return tuple(v%p if i==j else 0 for i in range(n))
    zero=mons(n)
    def rn(i):return (0,)*i+tuple(rng.randrange(p) for _ in range(n-i))
    def unit():return (rng.randrange(1,p),)+rn(1)[1:]
    def add(u,v):return tuple((x+y)%p for x,y in zip(u,v))
    def neg(u):return tuple(-x%p for x in u)
    def mul(u,v):return tuple(sum(u[i]*v[h-i] for i in range(h+1))%p for h in range(n))
    def scale(s,v):return tuple(mul(s,x) for x in v)
    def up(i,x):return ((0,)*i+x)[:n]
    def down(i,x):
        assert not any(x[:i])
        return (x+(0,)*i)[i:]
    A,U=unit(),unit()
    if c is not None:
        if e is None:A,U=mons(0,c),mons(0)
        else:A,U=mons(0),add(mons(0),mons(2,c))
    z,y=up(a,A),up(b,U)
    u=mons(0)
    for _ in range(m):u=mul(z,u)
    i,d=n-a,n-b
    def di(v):return mul(add(mul(y,y),neg(mul(z,mul(u,u)))),v[1]),mul(z,v[0])
    def dm(v):
        r,s,t,w=v
        return (add(neg(mul(mul(z,u),s)),mul(mul(z,y),t)),
                add(mul(mul(z,u),r),mul(mul(z,y),w)),
                add(mul(y,r),mul(mul(z,u),w)),add(mul(y,s),neg(mul(mul(z,u),t))))
    def f(v):return neg(mul(y,v[1])),zero,neg(v[0]),mul(u,v[1])
    def g(v):return add(mul(u,v[1]),neg(mul(y,v[2]))),neg(v[0])
    def tau(v):return neg(mul(z,v[2])),mul(z,v[3]),neg(v[0]),v[1]
    def frame(x):
        m=len(x)//2
        return tuple(up(i if m==1 else d,w) for w in x[:m])+x[m:]
    def div(x,k):
        m=len(x)//2
        depth=i if m==1 else d
        width=n-depth-k
        assert width>0
        assert (di if m==1 else dm)(x)==(zero,)*len(x)
        # Arbitrary ambiguity after division. Includes lifts differing by
        # terms whose multiples become boundaries rather than zero.
        return tuple(add(down(k+depth*(j<m),v),rn(width)) for j,v in enumerate(x))
    def same(x,w,b):return all(v[:b]==t[:b] for v,t in zip(x,w))
    for trial in range(6):
        src=2 if e is not None else 4
        v=tuple(mons(0) if trial==j else zero for j in range(src)) if trial<src else tuple(rn(0) for _ in range(src))
        if e is not None:
            assert i+2*e+(a//2-e)==b # i=l-e
            fg=div(g(frame(div(f(frame(v)),i))),d)
            assert same(fg,scale(up(e+e,U),v),a//2+e)
            w=tuple(rn(0) for _ in range(4))
            assert same(div(tau(tau(frame(w))),0),scale(z,w),b)
        else:
            assert a>=2*d
            tt=div(tau(frame(div(tau(frame(v)),d))),d)
            assert same(tt,scale(up(a-2*d,A),v),b-d)
            assert (a-2*d)<(b-d)
    if c is not None:
        print("fixture",p,n,m,a,b,e,c,"first controlling digit",(A[0] if e is None else 2*c)%p)

for c in [3,1]:test(5,15,1,8,12,1,c)
for c in [1,2]:test(5,5,1,4,3,None,c)
for p in [3,5,7]:
    for m in [1,2,3]:
        cases=0
        for q in range(2,6):
            for e in range(1,q):
                test(p,(2*m+2)*q-e,m,2*q,(2*m+1)*q,e)
                cases+=1
        high=[(n,a,b) for n in range(3,16) for a in range(1,n) for b in range(1,n)
              if 2*b<a*(2*m+1) and a+2*b>=2*n]
        for n,a,b in rng.sample(high,20):test(p,n,m,a,b)
        print("passed",p,m,cases,"negative and 20 dominant")

