"""Exact replay. Integer polynomial certificate, no CAS, Python 3.
Also exhausts all binary z tails through the obstruction and checks
the exact neighboring family by full polynomial identities.
"""
from collections import Counter
from itertools import product
assert __debug__

# Sparse integer polynomial in independent jet-tail symbols.
# Keys are ordered tuples with repetitions. Never use x^2=x.
one={():1}
def clean(a):return {m:c for m,c in a.items() if c}
def add(*aa):
    b=Counter()
    for a in aa:b.update(a)
    return clean(b)
def neg(a):return {m:-c for m,c in a.items()}
def mul(a,b):
    z=Counter()
    for m,x in a.items():
        for n,y in b.items():z[tuple(sorted(m+n))]+=x*y
    return clean(z)
def gen(s):return {(s,):1}
def cv(a,b,n):return add(*(mul(a[i],b[n-i]) for i in range(n+1)))
def prodseries(a,b):return [cv(a,b,n) for n in range(7)]
symbols=set()
def tail(s,const=0,lin=0):
    assert const in (0,1) and lin in (0,1)
    names=[s+str(i) for i in range(2,7)]
    assert not symbols.intersection(names)
    symbols.update(names)
    return [one if const else {},one if lin else {}]+list(map(gen,names))
X=[[tail('X%d%d'%(r,j),0,int(r==j==0)) for j in range(3)] for r in range(3)]
B=[[tail('B%d%d'%(j,i),int((j,i) in ((1,1),(2,2),(1,3),(2,3))),int((j,i)==(0,3))) for i in range(4)] for j in range(3)]
U=[[tail('U%d%d'%(r,i),int((r,i) in ((1,0),(0,1),(0,2),(1,2)))) for i in range(4)] for r in range(3)]
V=[tail('V%d'%i) for i in range(4)]
z=tail('z',0,1)
assert len(symbols)==190
Z2=prodseries(z,z)
Z6=prodseries(prodseries(Z2,Z2),Z2)
def equation(i,r,n):
    target=Z6[n] if (i,r)==(0,2) else Z2[n] if (i,r)==(3,0) else {}
    return add(*(cv(X[r][j],B[j][i],n) for j in range(3)),cv(U[r][i],V[i],n),neg(target))
# Every listed equation is a necessary equation modulo t^7. Deduce
# zero only by integer linear combinations or discarding terms already
# multiples of a previously deduced zero. Works over every field.
dead=set()
def reduce0(a):return {m:c for m,c in a.items() if not dead.intersection(m)}
def force(name,*triples):
    y=reduce0(add(*(equation(*u) if s==1 else neg(equation(*u)) for s,*u in triples)))
    assert y==gen(name),(name,y)
    assert name in symbols and name not in dead
    dead.add(name)
# tuples (sign, label, output, t-degree)
force("V22",(1,1,1,2),(1,2,1,2),(-1,3,1,2))
force("V12",(1,1,0,2),(1,2,0,2),(-1,3,0,2))
for i in (1,2):
    for r in range(3):force('X%d%d2'%(r,i),(1,i,r,2))
for i in (1,2):force('X2%d3'%i,(1,i,2,3))
force("X202",(1,3,2,3))
for i in (1,2):force('X2%d4'%i,(1,i,2,4))
force("V02",(1,0,1,2))
for n in (3,4):
    force('B00%d'%(n-1),(1,0,0,n))
    force('V0%d'%n,(1,0,1,n))
assert len(dead)==18
assert reduce0(equation(0,2,6))==neg(one)
print("Universal certificate:",len(symbols),"independent tail variables,",len(dead),"forced zeros")
print("Last g-equation, degree 6: -1 = 0 over Z. F2 reduction: 1 = 0.")

# Independent exact k[t] checks. Sparse dictionaries indexed by t-degree.
def T(n,c=1):
    assert n>=0
    return {n:c%p} if c%p else {}
def sumt(*args):
    r=Counter()
    for x in args:r.update(x)
    return {n:c%p for n,c in r.items() if c%p}
def shift(A,d,c=1):
    return sumt(*(T(n+d,c*y) for n,y in A.items()))
def mt(A,B):
    return sumt(*(shift(A,n,c) for n,c in B.items()))
def power(A,n):
    b=T(0)
    for i in range(n):b=mt(A,b)
    return b
def entry(X,B,U,V,r,i):
    return sumt(*(mt(X[j][r],B[i][j]) for j in range(3)),mt(U[i][r],V[i]))
def ex(N,z,Y):
    a=N-1;Q=power(z,2*a)
    e=(T(0),{},{});f=({},T(0),{});o=({},{},{})
    X=[(T(a),{},{}),o,o]
    B=[o,f,({},{},T(0)),(T(a),T(0),T(0))]
    U=[f,e,(T(0),T(0),{}),o];V=[{} for i in range(4)]
    jet=(X,B,U,V)
    def target(r,i):return Q if (r,i)==(0,3) else Y if (r,i)==(2,0) else {}
    def match(other):
        for j in range(4):
            for x,y in zip(jet[j],other[j]):
                for b,c in zip(x if j<3 else (x,),y if j<3 else (y,)):
                    assert min(sumt(b,shift(c,0,-1)),default=10**6)>=N
    # Witness with exact third output column (label 3).
    BB=B.copy();BB[3]=(shift(Q,-a),T(0),T(0))
    approx=(X,BB,U,V);match(approx)
    for r,i in product(range(3),range(4)):
        assert entry(*approx,r,i)==({} if i==0 else target(r,i))
    if min(Y,default=10**6)<3*N+1:
        assert N==2 and min(Y)==6
        assert Y.get(6)==1
        return False
    # Exact positive control, using invisible pivot and private tails.
    M=shift(Y,-(3*N-1)); assert min(M,default=10**6)>=2
    S=sumt(Q,T(2*N-1))
    XX=[(T(a),{},shift(M,a)),(T(2*N-1,-1),{},{}),o]
    BB[0]=(T(2*N),T(N),{});BB[3]=(shift(S,-a),T(0),T(0))
    UU=U.copy();UU[3]=({},{},shift(mt(M,S),-N,-1))
    VV=[{},T(2*N-1),{},T(N)]
    exact=(XX,BB,UU,VV);match(exact)
    for r,i in product(range(3),range(4)):
        assert entry(*exact,r,i)==target(r,i)
    return True
for p in (2,3,5):
    n=0
    for c in product(range(p),repeat=5):
        z=sumt(T(1),*(T(i+2,x) for i,x in enumerate(c)))
        assert not ex(2,z,power(z,6))
        assert ex(2,z,power(z,7))
        n+=1
    print("F%d: %d z tails through degree 6, mod-t^6 witnesses and exact degree-7 neighbors"%(p,n))
    for N in (2,3,4,7,12):
        z=sumt(T(1),T(N,-1),T(N+2))
        for c in range(1,p):
            assert ex(N,z,sumt(T(3*N+1,c),T(3*N+3,-1)))
print("Signed first attainable digit checks for N=2,3,4,7,12: PASS")
