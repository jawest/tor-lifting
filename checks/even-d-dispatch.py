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
    H=sum(O)
    D=A+B-I
    S=sum(lens)
    top=max(lens)
    rec=max(S,n+top)
    hide=L==n
    special=hide and c<n and H>=2*n
    branch=top<n and S>=2*n and D>=n
    assert branch==special
    if hide:
        assert H>=n and rec==H
        assert lens==[min(o,H-n) for o in O]
        assert min(D,n)==min(H-n,n)
        arc=c==n
    else:
        depth=min(L,a+b,ordF-n)
        assert lens==[min(o,depth) for o in O]
        arc=ordF>=n+min(L,a+b)
    center=not (Y[0] or Z[0])
    if not branch:
        accept=top>=n or not center or A>0 and S<=2*D
        assert accept==arc,(tag,L,O,lens,I,arc)
        if not accept: assert n+D==ordF
    out='square' if branch else ('arc' if arc else 'last'+str(ordF))
    print(p,Q,tag,n,L,O,lens,I,D,out)
    if tag=="iso":
        # Verify the three homology bases and six arrow matrices over B.
        L0=X[2]
        assert n==3 and Y==power(1) and Z==add(power(3),power(2),-1)
        zero=power(3)
        scale=lambda c,v:[(c*i)%p for i in v]
        tau=lambda i,v:mul(power(i),v[:n])+mul(power(i),v[n:])
        H=[Z,U,V]
        wz=[power(1)+zero,zero+power(1)]
        wf=[power(2)+zero,scale(L0,power(1))+power(0)]
        bases=[wz,wf,wf]
        rank=lambda S: len(rref(S,p)[0])
        def matrices(j):
            g=mul(H[(j+1)%3],H[(j+2)%3])
            def mv(v,e):
                u,w=v[:n],v[n:]
                return add(mul(X,u),mul(g,w),e)+add(mul(X,w),mul(H[j],u),e)
            return [mv(basis(i),1) for i in range(2*n)],[mv(basis(i),-1) for i in range(2*n)]
        for j,bs in enumerate(bases):
            bj,dj=matrices(j)
            assert rank(bj+bs)==rank(bj)+2==2*n-rank(dj)
            assert rank(bj+bs+kernel(dj,p))==rank(bj)+2
            assert rank(bj+[tau(1,b) for b in bs])==rank(bj)
        def trans(j,v):
            a,b=v
            if j==0:return [a,L0*a+(1+L0**2)*b]
            return [(1+L0**2)*a,b]
        def orig(j,k,v):
            a,b=v
            if j==0:return [b,0]
            if k==0:return [b,0]
            return [-b,0]
        def rep(j,v):
            a,b=trans(j,v)
            return add(scale(a,bases[j][0]),scale(b,bases[j][1]))
        for j in range(3):
            for k in range(3):
                if j==k:continue
                bk,_=matrices(k)
                for v in [[1,0],[0,1]]:
                    a=rep(j,v)
                    result=mul(H[3-j-k],a[n:])+a[:n]
                    residual=add(result,rep(k,orig(j,k,v)),-1)
                    assert rank(bk+[residual])==rank(bk)
    return tuple(lens),I,out

print("p q tag N ordx orders_zuv lengths_zu_v image_zu D decision")
from itertools import product
for Q in [2,3]:
    for N in [1,2,3]:
        jets=[dict(enumerate(v)) for v in product(range(3),repeat=N)]
        for x,y,z in product(jets,repeat=3):
            run(3,Q,N,x,y,z,'all')
for Q in [2,3,4,5]:
    for p in [3,5]:
        for sign in [-1,1]:
            n=2*Q+2
            assert run(p,Q,n,{}, {Q:sign},{1:1},'hidden'+str(sign))[2]=='arc'
            a0=run(p,Q,n,{}, {Q:sign,n-1:sign},{1:1},'almost'+str(sign))
            assert a0[2]=='last'+str(n+Q)
            # Three distinct visible orders, no homological shortening
            # of the two smaller orders, shortening of the third.
            assert run(p,Q,Q+4,{}, {Q:sign,Q+3:-sign},{1:1},'deep'+str(sign))[2]=='last'+str(2*Q+4)
            assert run(p,Q,5,{}, {1:sign},{},'zero-z')[2]=='arc'
            assert run(p,Q,4,{}, {},{2:sign},'two-hidden')[2]=='arc'
            assert run(p,Q,5,{}, {3:sign},{4:-1},'square')[2]=='square'
            # Same visible factors and centered data, x invisible vs visible.
            for x in [{},{2:sign}]:
                assert run(p,Q,3,x,{1:sign},{2:-1},'collision')==((1,1,1),1,'last4')
            assert run(p,Q,6,{}, {4:sign},{4:1},'need-arrow')==((4,4,4),2,'square')
            assert run(p,Q,6,{5:sign},{4:sign},{4:1},'need-arrow')==((4,4,4),4,'last10')
        assert run(p,Q,3,{}, {1:1},{1:1},'center')==((0,0,0),0,'last3')
        assert run(p,Q,3,{}, {0:1},{},'smooth')==((0,0,0),0,'arc')
        assert run(p,Q,3,{}, {},{},'all-zero')==((3,3,3),3,'arc')

for p in [3,5]:
    for x in [{},{2:1}]:
        assert run(p,2,3,x,{1:1},{2:-1},"iso")==((1,1,1),1,"last4")
    for sign in [-1,1]:
        assert run(p,2,4,{}, {2:sign},{2:1},'arrow-low')==((2,2,2),2,'last6')
        assert run(p,2,4,{3:sign},{2:sign},{2:1},'arrow-low')==((2,2,2),1,'arc')
        assert run(p,2,6,{}, {4:sign},{3:1},'wrong-D4')==((3,4,4),2,'last11')

