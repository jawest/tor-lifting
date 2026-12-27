#!/usr/bin/env python3
"""Independent finite checks. Polynomial tuples in increasing degree."""
from itertools import product

N = 7
def conv(x, y, m):
    return tuple(sum(x[j]*y[i-j] for j in range(i+1)) % p for i in range(m))

def column(x, n):
    return (0,)*n + x[:N-n]

def pivot(v):
    return next((i for i, a in enumerate(v) if a), None)

def elim(v, basis, pad=0):
    while (i:=pivot(v[:len(v)-pad])) in basis:
        v = tuple((a-v[i]*b) % p for a,b in zip(v,basis[i]))
    return v

def exponent(x,y,z,flip=False):
    w=conv(z,z,N)
    cols=[]
    for f,g in ((tuple(-u%p for u in w),x), (y if flip else tuple(-u%p for u in y),w)):
        cols.extend(column(f,i)+column(g,i) for i in range(N))
    basis,ker={},[]
    for j,c in enumerate(cols):
        v=elim(c+tuple(int(k==j) for k in range(2*N)),basis,2*N)
        i=pivot(v[:2*N])
        if i is None:
            ker.append(v[2*N:])
        else:
            basis[i]=tuple(a*pow(v[i],-1,p)%p for a in v)
    image={k:v[:2*N] for k,v in basis.items()}
    assert all(not any(elim(c,image)) for c in cols)
    assert all(all(sum(v[j]*cols[j][i] for j in range(2*N))%p==0
                   for i in range(2*N)) for v in ker)
    return next(n for n in range(N+1) if all(not any(elim(
        column(v[:N],n)+column(v[N:],n),image)) for v in ker))

def lifts(x,y,z,m):
    tails=list(product(range(p),repeat=m-N))
    cubes={conv(z+t,z+t,m) for t in tails}
    targets={conv(w,w,m) for w in cubes}
    return any(conv(x+u,y+v,m) in targets for u in tails for v in tails)

for p in (2,3):
    for a,b in ((3,5),(5,3),(4,4)):
        u=(1,1)+(0,)*(N-2)
        x,z=column(u,a),column(u,2)
        good=column(conv(conv(u,u,N),u,N),b)
        bad=tuple((c-int(i==b+1))%p for i,c in enumerate(good))
        assert (exponent(x,bad,z),exponent(x,good,z))==(2,min(a,b))
        assert lifts(x,bad,z,9) and not lifts(x,bad,z,10)
        assert lifts(x,good,z,10)
        wrong=exponent(x,bad,z,True)
        assert wrong==(1 if p==3 else 2)
        print(p,a,b,"bad 2, good",min(a,b),"wrong upper-right sign",wrong,"last bad precision 9")

