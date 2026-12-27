"""Independent brute force over F2[T]/T^M with four terms of ranks 1,2,2,1."""
from itertools import product

def multiply(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        b>>=1
    return c

def enumerate_jets(m):
    e=range(1<<m)
    mul=[[multiply(a,b)&((1<<m)-1) for b in e] for a in e]
    def kernel(a,b,c,d):
        ra,rb,rc,rd=mul[a],mul[b],mul[c],mul[d]
        return {(x&3,y&3) for x in e for y in e if ra[x]==rb[y] and rc[x]==rd[y]}
    collected={}
    for a,b,c,d in product(e,repeat=4):
        B=(a&3,b&3,c&3,d&3)
        L,R,J=collected.setdefault(B,(set(),set(),set()))
        rows=kernel(a,c,b,d)
        cols=kernel(a,b,c,d)
        L.update(rows)
        R.update(cols)
        J.update(product(rows,cols))
    # Agreement for a prescribed middle jet between every independent pair
    # of outer jets and the actual list through one COMMON middle lift.
    for L,R,J in collected.values():
        assert J==set(product(L,R))
    return {(A,B,C) for B,(_,_,J) in collected.items() for A,C in J}

lengths=[enumerate_jets(m) for m in (2,3,4)]
assert lengths[0]>lengths[1]==lengths[2]
print('F2 ranks 1,2,2,1 at N=2, counts through M=2,3,4:',*[len(z) for z in lengths])
print('pairwise tests predict joint extendibility for every input at all three precisions')

# Four-term signed polynomial control. Each identity tested at 10 points
# over Q, enough for all polynomials of degree <=7 here.
for t in range(-4,6):
    def residues(a,b,c,d):
        return t*a-t**2*c,t*b-t**2*d,t**2*a-t*b,t**2*c-t*d
    raw=residues(t**3,0,t**2,t**3)
    assert raw==(0,-t**5,t**5,0)
    L=residues(t**3+t**5,t**4,t**2+t**4,t**3)
    R=residues(t**3,t**4,t**2+t**4,t**3+t**5)
    assert L==(0,0,t**7,t**6)
    assert R==(-t**6,-t**7,0,0)
    assert residues(t**3,t**4,t**2,t**3)==(0,0,0,0)
print('signed four-term joint correction and incompatible isolated corrections passed')

