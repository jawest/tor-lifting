"""Independent finite-field first-homology and residual checks."""
def rref(cols,p):
    M=list(map(list,cols))
    if not M: return [],[]
    piv=[]
    for c in range(len(M[0])):
        j=next((j for j in range(len(piv),len(M)) if M[j][c]%p),None)
        if j is None: continue
        i=len(piv); piv.append(c)
        M[i],M[j]=M[j],M[i]
        M[i]=[x*pow(M[i][c],-1,p)%p for x in M[i]]
        for j in range(len(M)):
            if j!=i:
                M[j]=[(x-M[j][c]*y)%p for x,y in zip(M[j],M[i])]
    return piv,M[:len(piv)]
def basis(i): return [int(i==j) for j in range(2*n)]
def kernel(cols,p):
    piv,R=rref(zip(*cols),p)
    ans=[]
    for j in range(2*n):
        if j in piv:continue
        v=basis(j)
        for i,c in enumerate(piv):v[c]=-R[i][j]%p
        ans.append(v)
    return ans

def run(p,N,x,y,z,tag):
    global n
    n=N
    def trunc(f):return [(f.get(i,0)%p) for i in range(n)]
    def add(f,g,r=1):return [(i+r*j)%p for i,j in zip(f,g)]
    def mul(f,g,sz=None):
        v=[0]*(sz or n)
        for i,t in enumerate(f):
            for j,u in enumerate(g):
                if i+j<len(v):v[i+j]=(v[i+j]+t*u)%p
        return v
    def power(i):return trunc({i:1})
    def order(v):return next((i for i,b in enumerate(v) if b),len(v))
    X,Y,Z=map(trunc,[x,y,z])
    H=[i*pow(2,-1,p)%p for i in add(Y,Z)]
    F=add(mul(X,X,3*n),mul(mul(Y,Z,3*n),H,3*n),-1)
    if order(F)<n:
        assert tag=='all'
        return
    L=order(X)
    O=list(map(order,[Y,Z,H]))
    a,aa,b=sorted(O)
    assert a==aa
    def pair(y,z,h):
        x=X
        def d(v,a,b,e):
            u,w=v[:n],v[n:]
            return add(mul(x,u),mul(mul(b,h),w),e)+add(mul(x,w),mul(a,u),e)
        def A(v):return mul(h,v[n:])+v[:n]
        def T(v,i):return mul(power(i),v[:n])+mul(power(i),v[n:])
        C=[basis(i) for i in range(2*n)]
        for v in C:
            for e in [1,-1]:
                assert d(A(v),z,y,e)==A(d(v,y,z,e))
                assert not any(d(d(v,y,z,e),y,z,-e))
                assert not any(d(d(v,z,y,e),z,y,-e))
        B=lambda a,b:[d(v,a,b,1) for v in C]
        Z=lambda a,b:kernel([d(v,a,b,-1) for v in C],p)
        rank=lambda S:len(rref(S,p)[0])
        def vector(K,B,f):return [rank(B+[T(f(v),i) for v in K])-rank(B) for i in range(n)]
        S=vector(Z(y,z),B(y,z),lambda v:v)
        A0=vector(Z(y,z),B(z,y),A)
        def exp(V):return (V+[0]).index(0)
        return exp(S),exp(A0)
    A,I=pair(Y,Z,H)
    B,J=pair(Y,H,Z)
    C,K=pair(Z,H,Y)
    E,_=pair(H,Y,Z)
    assert A==B
    lens=[A,C,E]
    r,i,s=min(lens),min(I,J,K),max(lens)
    D=2*r-i
    assert D==min(L,2*a,order(F)-n)
    S=sum(O)
    if L==n:
        assert lens==[min(j,S-n) for j in O]
        assert max(sum(lens),n+s)==S
    if D<n:
        arc=a==0 or (r>0 and s+2*i==2*r)
        last=n+D
    else:
        assert n==D==L and O==lens
        last=2*r+s
        arc=s==n or (last%2==0 and any(t*t%p==(-F[last])%p for t in range(p)))
    if L<n:
        expect=order(F)>=n+min(L,2*a)
    else:
        expect=b==n or (S>=2*n and S%2==0 and Y[O[0]]*Z[O[1]]*H[O[2]]%p in {t*t%p for t in range(p)})
    assert arc==expect, (p,n,tag,L,O,lens,I,J,K,r,i,s,D,order(F),arc)
    if not arc:assert order(F)==last
    print(p,tag,n,L,O,order(F),lens,[I,J,K],D,'arc' if arc else last)
    return r,i,s,arc
print("p case N ordx orders ordF_capped3N endpoint_exp arrow_exp D result")
from itertools import product
for N in [1,2]:
    for x,y,z in product([dict(enumerate(v)) for v in product(range(3),repeat=N)],repeat=3):
        run(3,N,x,y,z,'all')
for p in [3,5,7]:
    for N in range(2,8):
        for a in range(1,N):
            for b in range(a,N+1):
                if 2*a+b<N: continue
                for L in [N-1,N]:
                    run(p,N,{L:2},{a:1},({a:1} if a==b else {a:-1,b:-2}),'atlas')
                    if a<b:
                        run(p,N,{L:1},{b:2},{a:1},'swap')
                        run(p,N,{L:1},{a:1},{b:2},'reflect')
    assert run(p,2,{0:1},{0:1},{0:1},'unit')==(0,0,0,True)
    assert run(p,2,{1:1},{1:1},{1:1},'erased')==(0,0,0,False)
assert run(3,6,{3:1},{2:1,3:1},{2:1,3:1},'F3_good')==(2,1,2,True)
assert run(3,6,{3:1,5:1},{2:1,3:1},{2:1,3:1},'F3_bad')==(2,2,2,False)
for N,a,b in [(5,3,4),(9,7,8)]:
    assert run(3,N,{},{a:1},{b:-1},'square')[-1]
    assert not run(3,N,{},{a:1},{b:1},'nonsquare')[-1]

