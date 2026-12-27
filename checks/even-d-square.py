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

def kernel(cols,p):
    piv,R=rref(zip(*cols),p)
    ans=[]
    for j in range(len(cols)):
        if j in piv:continue
        v=[0]*len(cols)
        v[j]=1
        for i,c in enumerate(piv):v[c]=-R[i][j]%p
        ans.append(v)
    return ans

def run(p,h,c):
    n=21
    def mono(i,w=1):return [w%p if j==i else 0 for j in range(n)]
    def add(u,v,e=1):return [(x+e*y)%p for x,y in zip(u,v)]
    def mul(u,v,m):
        r=[0]*m
        for i,x in enumerate(u):
            if x:
                for j,y in enumerate(v[:max(m-i,0)]):
                    if y:r[i+j]=(r[i+j]+x*y)%p
        return r
    z,y=mono(6),add(mono(18),mono(18+h,c))
    z3=mul(mul(z,z,n),z,n)
    factors=[z,add(y,z3,-1),add(y,z3)]
    orders=[next(i for i,x in enumerate(f) if x) for f in factors]
    assert orders==[6,18+h,18]
    # In H_f = ker d / im e with x=0 and product of complementary
    # factors zero, cycles have first coordinate divisible by T^(n-a).
    # Boundaries are 0 times (second-coordinate T^a multiples).
    # Apply the raw cross matrix before reading the target quotient.
    def arrow(a,b,w,vec):
        A=[0]*(n-a)+vec[:a]
        B=vec[a:]+[0]*(n-a)
        R=mul(w,B,n)
        assert not any(R[:n-b])
        return R[n-b:]+A[:b]
    def scale(m,g,v):
        return mul(g,v[:m],m)+mul(g,v[m:],m)
    def read(i,j):
        k=3-i-j
        a,b,f=orders[i],orders[j],orders[k]
        w=factors[k]
        assert not any(mul(w,factors[i],n)+mul(w,factors[j],n))
        def rel(vec):
            u,v=vec[:2*a],vec[2*a:]
            return add(arrow(a,b,w,u),scale(b,mono(n-a),v),-1)
        total=2*(a+b)
        ker=kernel([rel([int(s==t) for s in range(total)]) for t in range(total)],p)
        assert ker and all(not any(rel(v)) for v in ker)
        def valid(g):
            coeff=mul(mono(n-b+h),g,n)
            for vec in ker:
                u,v=vec[:2*a],vec[2*a:]
                if arrow(b,a,w,v)!=scale(a,coeff,u):return False
            return True
        U=w[f:]+[0]*f
        assert valid(U)
        assert valid(add(U,mono(n-f)))
        assert not valid(add(U,mono(n-f-1)))
        assert not valid(add(U,mono(0)))
        return U[0]
    digits=[read(1,2),read(0,2),read(0,1)]
    assert digits==[1,c%p,2]
    assert digits==[read(2,1),read(2,0),read(1,0)]
    S=sum(orders)
    prod=mul(mul(factors[0],factors[1],3*n),factors[2],3*n)
    assert not any(prod[:S]) and prod[S]==digits[0]*digits[1]*digits[2]%p!=0
    # First nonzero coefficient in the actual product versus square roots.
    admits=h%2==0 and any(x*x%p==prod[S] for x in range(p))
    assert admits==(h==2 and (c==2 or p==5))
    if admits:
        # Direct independent correction through 16 further digits.
        root=[next(x for x in range(p) if x*x%p==prod[S])]
        for j in range(1,17):
            root.append((prod[S+j]-sum(root[i]*root[j-i] for i in range(1,j)))*
              pow(2*root[0],-1,p)%p)
        x=[0]*(S//2)+root
        assert not any(x[:n]) and mul(x,x,S+17)==prod[:S+17]
    print(p,h,c,orders,digits,prod[S],"arc" if admits else f"last={S}")

print("field depth c orders digits leading outcome")
for p in (3,5,7):
    for h in (1,2):
        for c in (2,-2):
            run(p,h,c)
