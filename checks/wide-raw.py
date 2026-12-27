from random import Random
from itertools import product

def rank_kernel(A,p):
    A=[list(r) for r in zip(*A)]
    w=len(A[0]); piv=[]; i=0
    for j in range(w):
        r=next((r for r in range(i,len(A)) if A[r][j]%p),None)
        if r is None: continue
        A[i],A[r]=A[r],A[i]
        A[i]=[(x*pow(A[i][j],-1,p))%p for x in A[i]]
        for r in range(len(A)):
            if r!=i and A[r][j]:
                z=A[r][j]
                A[r]=[(a-z*b)%p for a,b in zip(A[r],A[i])]
        piv.append(j);i+=1
    K=[]
    for j in set(range(w))-set(piv):
        v=[0]*w;v[j]=1
        for i,k in enumerate(piv): v[k]=-A[i][j]%p
        K.append(v)
    return len(piv),K

rng=Random(419)
seen=[0,0,0]
for p,j,g,e0 in product((2,3,5),(1,2),range(1,5),range(1,9)):
    a=2*j; s=g; b=a+s; N=b+e0
    if g>2*j or e0>b: continue
    for u,v in [([1],[1]),([1],[0])]+[([1,rng.randrange(p)],[1]+[0]*i+[1,rng.randrange(p)]) for i in range(e0)]:
        def sh(c,d,n=1):return [(n*c[i-d])%p if 0<=i-d<len(c) else 0 for i in range(N)]
        def M(c,d,f,g):return [c(i)+f(i) for i in range(N)]+[d(i)+g(i) for i in range(N)]
        A=M(lambda i:sh([1],a+2*s+i,-1),lambda i:sh(v,b+i,-1),lambda i:sh(u,b+i),lambda i:sh([1],a+i))
        B=M(lambda i:sh([1],a+i),lambda i:sh(v,b+i),lambda i:sh(u,b+i,-1),lambda i:sh([1],a+2*s+i,-1))
        C=M(lambda i:sh([1],a+2*s+i),lambda i:sh(v,b+i),lambda i:sh(u,b+i,-1),lambda i:sh([1],a+i,-1))
        _,K=rank_kernel(A,p)
        rankB=rank_kernel(B,p)[0]; rankC=rank_kernel(C,p)[0]
        def kill(d,D,r,mix=0):return rank_kernel(D+[sh(x[:N],d+mix)+sh(x[N:],d) for x in K],p)[0]==r
        ell=next(i for i in range(N+1) if kill(i,B,rankB))
        Q=next(i for i in range(N+1) if kill(i,C,rankC,2*s))
        vals=[(sum(u[t]*v[h-t] for t in range(len(u)) if 0<=h-t<len(v))-(h==0))%p for h in range(N)]
        nu=next((i for i,x in enumerate(vals[:e0]) if x),e0)
        for M0 in range(N,2*b+e0+2):
            finite=(nu==e0 or M0<=2*b+nu)
            dec=(Q<=a-s+e0-min(e0,max(M0-2*b,0))) if ell==a else (M0<=N or ell>M0-N-1)
            assert finite==dec,(p,j,g,e0,u,v,ell,Q,M0,nu)
        seen[0 if ell<a else 1 if nu<e0 else 2]+=1
print('Independent signed raw-kernel cases (early, late, arc):',seen,'total',sum(seen))
