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

def run(p,Q,N,x,y,z,tag):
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
    if not any(X):return
    size=(2*Q+1)*n
    W=Z
    for _ in range(Q-1):W=mul(W,Z,size)
    U,V=add(Y,W,-1),add(Y,W)
    F=add(mul(X,X,size),mul(Z,add(mul(Y,Y,size),mul(W,W,size),-1),size),-1)
    if order(F)<n:
        assert tag=='all'
        return
    L=order(X)
    O=list(map(order,[Z,U,V]))
    a,b,c=sorted(O)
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
    A,I=pair(Z,U,V)
    B,J=pair(U,V,Z)
    C,K=pair(V,Z,U)
    E,_=pair(U,Z,V)
    _,K2=pair(Z,V,U)
    assert B==E
    lens=[A,B,C]
    ordF=order(F)
    control=min(L,a+b)
    arc=ordF>=n+control
    depth=min(control,ordF-n)
    assert lens==[min(o,depth) for o in O]
    for p1,p2,im in [(A,B,I),(B,C,J),(C,A,K),(A,C,K2)]:
        D=p1+p2-im
        acc=a==0 or (p1>0 and sum(lens)<=2*D)
        assert acc==arc, (p,n,tag,x,y,z,O,lens,im,D,arc)
        if not acc:assert n+D==ordF
    print(p,Q,tag,n,L,O,ordF,lens,[I,J,K2],('arc' if arc else str(ordF)))
    return arc,ordF
print("p q tag N ordx orders_zuv residual_order_capped(2q+1)N lengths images_zu_uv_zv outcome")
from itertools import product
for N in [1,2,3]:
    for x,y,z in product([dict(enumerate(v)) for v in product(range(3),repeat=N)],repeat=3):
        run(3,3,N,x,y,z,'all')
for p,Q in [(3,3),(5,5),(3,4),(7,3),(3,6)]:
    for n in range(4,8):
        for a in range(1,n):
            for b in range(1,n+1):
                if a+min(Q*a,b)*2<n: continue
                run(p,Q,n,{n-1:1},{b:1},{a:1},'chart')
                if b>Q*a:
                    for sign in [-1,1]:
                        run(p,Q,n,{n-1:1},{Q*a:sign,b:1},{a:1},'cancel')
    assert run(p,Q,7,{4:1},{1:1,2:1},{6:1},'z-high')[0]
    for sign in [-1,1]:
        for good in [1,-1]:
            n=Q+4
            ok,F=run(p,Q,n,{Q+2:1,Q+3:1},{Q:sign,Q+3:sign*good*pow(2,-1,p)},{1:1},'near')
            assert (ok,F)==(good==1,2*Q+4+int(good==1))
for sign in [-1,1]:
    for good in [1,-1]:
        assert run(3,3,7,{5:1,6:1},{3:sign,6:-sign*good},{1:1},f'D8_y{sign}_tail{-sign*good}')==(good==1,10+int(good==1))

