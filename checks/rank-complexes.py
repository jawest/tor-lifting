"""Raw finite lifts over F2[T], plus exact signed polynomial controls."""
from itertools import product

def mul(a,b):
    ans=0
    while b:
        if b&1: ans^=a
        b>>=1
        a<<=1
    return ans

def enumerate_jets(m):
    roots=range(1<<m)
    mm=[[mul(i,j)&((1<<m)-1) for i in roots] for j in roots]
    coordinates=list(product(roots,repeat=2))
    pairs=set()
    joint=set()
    alone=set()
    for a,b,c,d in product(roots,repeat=4):
        A=(a&3,b&3,c&3,d&3)
        ra,rb,rc,rd=mm[a],mm[b],mm[c],mm[d]
        kernel=[(i,j) for i,j in coordinates if ra[i]==rb[j] and rc[i]==rd[j]]
        cols={(i&3,j&3) for i,j in kernel}
        pairs.update((A,(i,h,j,l)) for (i,j),(h,l) in product(cols,repeat=2))
        if ra[d]!=rb[c]:continue
        alone.add(A)
        for (i,j),(h,l) in product(kernel,repeat=2):
            if mm[i][l]==mm[j][h]:joint.add((A,(i&3,h&3,j&3,l&3)))
    assert joint=={(A,B) for A,B in pairs if A in alone and B in alone}
    data={A:set() for A in alone}
    for A,B in joint:data[A].add(B)
    print('M',m,'single rank <=1',len(alone),'products',len(pairs),'rank-constrained products',len(joint))
    return pairs,alone,joint
two,three,four=map(enumerate_jets,(2,3,4))
assert two[2]>three[2]==four[2]
print('F2 N=2, 2x2, rank <=1 on both arrows. Actual lifts agree with separate conditions.')

# Exhaustive four-term check. Middle rank <=1, both exterior ranks <=1 automatic.
def triples(m):
    roots=range(1<<m)
    mm=[[mul(i,j)&((1<<m)-1) for i in roots] for j in roots]
    coordinates=list(product(roots,repeat=2))
    def kernel(a,b,c,d):
        ra,rb,rc,rd=mm[a],mm[b],mm[c],mm[d]
        return {(i&3,j&3) for i,j in coordinates if ra[i]==rb[j] and rc[i]==rd[j]}
    out={}
    for a,b,c,d in product(roots,repeat=4):
        if mm[a][d]!=mm[b][c]:continue
        B=(a&3,b&3,c&3,d&3)
        L,R,J=out.setdefault(B,(set(),set(),set()))
        rows=kernel(a,c,b,d)
        cols=kernel(a,b,c,d)
        L.update(rows)
        R.update(cols)
        J.update(product(rows,cols))
    for L,R,J in out.values():assert J==set(product(L,R))
    return {(u,B,v) for B,(_,_,J) in out.items() for u,v in J}
jets=[triples(m) for m in (2,3,4)]
assert jets[0]>jets[1]==jets[2]
print('F2 N=2 ranks 1,2,2,1 with middle rank <=1, direct counts:',*[len(j) for j in jets])
print('Separate constrained pair tests agree with a single common middle lift.')

# Signed identities evaluated on enough points for polynomial degree <=10.
for t in range(-6,7):
    assert t**3*(-t)+t**3*(t+t**2)==t**5
    assert (t**3+t**4)*(-t)+t**3*(t+t**2)==0
    assert (t**3+t**4)*t**3*t**3==t**9*(1+t)
print('N=4, r=2 nonzero signed residual, exact product and leading minor checked.')

