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
    if not any(X):return
    U,V=add(Y,mul(Z,Z),-1),add(Y,mul(Z,Z))
    F=add(mul(X,X,5*n),mul(Z,add(mul(Y,Y,5*n),mul(mul(Z,Z,5*n),mul(Z,Z,5*n),5*n),-1),5*n),-1)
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
    r=min(lens)
    i=min(I,J,K2)
    old=a==0 or (r>0 and max(lens)+2*i==2*r)
    oldfails=old!=arc or (not arc and n+2*r-i!=ordF)
    if n<4:assert not oldfails
    print(p,tag,n,L,O,ordF,lens,[I,J,K2],('arc' if arc else str(ordF)),int(oldfails))
    return arc,oldfails
print("p tag N ordx orders_zuv residual_order_capped5N lengths images_zu_uv_zv outcome D4failure")
from itertools import product
for N in [1,2,3]:
    for x,y,z in product([dict(enumerate(v)) for v in product(range(3),repeat=N)],repeat=3):
        run(3,N,x,y,z,'all')
for p in [3,5,7]:
    for n in range(4,9):
        for a in range(1,n):
            for b in range(1,n+1):
                if a+min(2*a,b)*2<n: continue
                y={b:1}
                run(p,n,{n-1:1},y,{a:1},'chart')
                if b>2*a:
                    for sign in [-1,1]:
                        run(p,n,{n-1:1},{2*a:sign,b:1},{a:1},'cancel')
    # An actual correction to z at degree N, when the naive x correction would be too late.
    assert run(p,7,{4:1},{1:1,2:1},{6:1},'z-high')[0]
    assert run(p,8,{5:1},{2:1,7:pow(2,-1,p)},{1:1},'minus-high')[0]
    assert run(p,2,{0:1},{},{0:-1},'unit')[0]
    assert not run(p,2,{1:1},{1:1},{1:1},'center')[0]
assert run(3,4,{3:1},{2:1,3:-1},{1:1},'F3-good')==(True,True)
assert run(3,4,{3:1},{2:1,3:1},{1:1},'F3-bad')==(False,True)
assert run(5,4,{3:1},{2:1},{2:1},'F5-bare-good')[0]
assert not run(5,4,{3:2},{2:1},{2:1},'F5-bare-bad')[0]

