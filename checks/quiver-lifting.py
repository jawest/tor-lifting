"""Independent enumeration, F2[T]/T^M and signed F3 check."""
from itertools import product
def check(M):
    n=1<<M
    def mul(a,b):
        x=0
        while b:
            if b&1:x^=a
            a,b=a<<1,b>>1
        return x&(n-1)
    p=[[mul(i,j) for j in range(n)] for i in range(n)]
    red=lambda x:tuple(i&3 for i in x)
    rows=list(product(range(n),repeat=2))
    kernel={(a,b):[(x,y) for x,y in rows if p[a][x]==p[b][y]] for a,b in rows}
    paths={red(v):set() for v in rows}
    for w in rows:
        paths[red(w)].update(map(red,kernel[w]))
    joint=set(); doubled=set(); singles=set(); small=set()
    for a,b,c,d in product(range(n),repeat=4):
        r=red((a,b,c,d))
        if p[a][d]==p[b][c]:small.add(r)
        if p[a][a]==p[b][c] and p[b][a]==p[b][d] and p[c][a]==p[c][d] and p[d][d]==p[b][c]:
            singles.add(r)
        cols={red(v) for v in kernel[a,b] if p[c][v[0]]==p[d][v[1]]}
        if (r[0],r[2]) in cols and (r[1],r[3]) in cols:doubled.add(r)
        joint.update((r,v) for v in cols)
    pairwise={(r,v) for r in product(range(4),repeat=4) for v in paths[r[:2]]&paths[r[2:]]}
    assert doubled==singles
    if M>2:assert joint<pairwise
    print('F2 N=2 M=%d. Loop actual, two copies, rank cap 1, joint fork, separate:'%M,
          len(singles),len(doubled),len(singles&small),len(joint),len(pairwise))
    return singles,small,joint,pairwise
s2=check(2);s3=check(3);s4=check(4)
assert s3==s4 and s2[0]>s3[0] and s2[2]>s3[2]
# Alternative rank-capped loop comparison, independently enumerate.
for M in (2,3,4):
    n=1<<M
    p=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            p[a][b]=(p[a][b>>1]<<1 ^ (a if b&1 else 0))&(n-1)
    rankloop=set()
    for a,b,c,d in product(range(n),repeat=4):
        if p[a][d]!=p[b][c]:continue
        if p[a][a]==p[b][c] and p[b][a]==p[b][d] and p[c][a]==p[c][d] and p[d][d]==p[b][c]:
            rankloop.add(tuple(i&3 for i in (a,b,c,d)))
    L,S,*_={2:s2,3:s3,4:s4}[M]
    assert rankloop==L&S
# Signed F3 fork, A1=(T,0), A2=(T,-T^2), B=(0,T^2).
# Beyond T^3 only the digit at 3 of B[0] can enter degree 4.
def mul(a,b):return tuple(sum(a[i]*b[t-i] for i in range(t+1))%3 for t in range(5))
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def choices(x):
    for i,j in product(range(3),repeat=2):yield (*x,i,j)
ok=[]
for z in (0,-1):
    feasible=set()
    for x,y in product(choices((0,0,0)),choices((0,0,1))):
        out={add(mul(a,x),mul(b,y)) for a,b in product(choices((0,1,0)),choices((0,0,z)))}
        assert out=={(0,0,0,0,(x[3]+z)%3)}
        if (0,)*5 in out:feasible.add(x[3])
    ok.append(feasible)
assert ok==[{0},{1}]
print('F3 N=3 M=5. All 3^8 tails per path. Allowed T^3 digits of B[0]:',ok)
print('All checks passed.')

