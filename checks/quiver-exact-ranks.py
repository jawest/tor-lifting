"""Independent finite audit of prescribed ranks on centered loops.
For N=2 each arrow is T*C. Arc equations force C_i*C_j=0.
Over F2 in dimension four and prescribed ranks (1,1,2),
any valid generic arc has common incoming and outgoing ranks two.
Independently enumerate the allowed constant planes in F2^4,
then compare with the visible aggregate test on all candidate triples.
"""
from itertools import product, combinations
from functools import lru_cache
def span(vectors):
    w={0}
    for v in vectors:
        w |= {x^v for x in w}
    return frozenset(w)
def mat(cols):
    f=[0]
    for c in cols:f += [x^c for x in f]
    return tuple(f)
def orth(a,b):
    return not any(a[x] for x in cols[b])
def rk(vec):return len(span(vec)).bit_length()-1
def tr(A):
    return tuple(sum(((A[1<<i]>>j)&1)<<i for i in range(4)) for j in range(4))
cols={}
for col in product(range(16),repeat=4):
    A=mat(col)
    if all(A[x]==0 for x in col):cols[A]=col
rows={a:tr(a) for a in cols}
small={a for a in cols if rk(cols[a])<=1}
assert (len(small),len(cols))==(106,316)
planes={span((a,b)) for a,b in combinations(range(1,16),2)}
assert len(planes)==35
compatible={a:{b for b in cols if orth(a,b) and orth(b,a)} for a in cols}
by_plane=set()
for W in planes:
    inside={a for a in cols if all(x in W for x in cols[a]) and all(a[x]==0 for x in W)}
    assert len(inside)==16
    by_plane.update(product(small&inside,small&inside,inside))
naive=0
actual=set()
for a in small:
    for b in small&compatible[a]:
        for c in compatible[a]&compatible[b]:
            naive+=1
            inc=rk(cols[a]+cols[b]+cols[c])
            out=rk(rows[a]+rows[b]+rows[c])
            if max(inc,2)+max(out,2)<=4: actual.add((a,b,c))
assert actual==by_plane and len(actual)<naive
print('F2 N=2 centered, dimensions 4, labeled loops of requested ranks (1,1,2)')
print('individually bounded and pair equations:',naive)
print('aggregate test:',len(actual),'independent plane test:',len(by_plane))
print('false positives from individual maxima:',naive-len(actual))
# All three arrows visibly nonzero, one direction out of the common kernel.
bad=tuple(mat((0,0,0,1<<j)) for j in range(3))
assert bad not in by_plane and all(b in compatible[a] for a in bad for b in bad)
assert tuple(map(rk,([v for a in bad for v in cols[a]],[v for a in bad for v in rows[a]])))==(3,1)
assert tuple(mat(rows[a]) for a in bad) not in by_plane
# Signed F3 correction. A=T*H, B=T^2*H. Changing the negative signs breaks A*B.
def mul(a,b):
    return tuple(sum(a[2*i+t]*b[2*t+j] for t in range(2))%3 for i in range(2) for j in range(2))
H=(1,-1,1,-1)
assert mul(H,H)==(0,0,0,0)
wrong=(1,1,1,1)
assert mul(wrong,H)==(2,1,2,1)
print('F3 signed control: coefficient T^3 of wrong B*A =',mul(wrong,H))
print('All controls passed.')

