"""Brute force finite extra precision up to N. No order-based lift solver."""
from collections import defaultdict
from itertools import product


def table(p, n):
    """Little-endian base-p digits, with truncated polynomial multiplication."""
    r = range(p**n)
    w = [p**j for j in range(n)]
    digits = [[a // c % p for c in w] for a in r]
    def mul(a, b):
        return sum(w[j] * (sum(a[i]*b[j-i] for i in range(j+1)) % p)
                   for j in range(n))
    return [[mul(a, b) for b in digits] for a in digits]


def projection(p, n, m, i, prod):
    """All length-m solutions projected down to n, by direct enumeration."""
    r = range(p**m)
    q = p**n
    xy = defaultdict(set)
    for a, b in product(r, repeat=2):
        xy[prod[a][b]].add((a % q, b % q))
    out = set()
    for c in r:
        d = 1
        for _ in range(2*i):
            d = prod[c][d]
        out.update((a,b,c % q) for a,b in xy[d])
    return out


def test(p, n):
    prods = {m: table(p,m) for m in range(n, 2*n+1)}
    r = range(p**n)
    w = [p**j for j in range(n)]
    digits = [[a // c % p for c in w] for a in r]
    def add(a,b):
        return sum(c*((x+y)%p) for c,x,y in zip(w,digits[a],digits[b]))
    def neg(a):
        return sum(c*((-x)%p) for c,x in zip(w,digits[a]))
    plus = [[add(a,b) for b in r] for a in r]
    minus = [neg(a) for a in r]
    val = [next((j for j,x in enumerate(row) if x),n) for row in digits]
    mul = prods[n]
    vectors = list(product(r,repeat=2))
    for i in (1,2,3):
        pool = {m: projection(p,n,m,i,t) for m,t in prods.items()}
        counts = defaultdict(int)
        for jet in pool[n]:
            x,y,z = jet
            b = 1
            for _ in range(i):
                b = mul[b][z]
            v = min(val[x],val[y],val[b])
            assert v == min(val[x],val[y],i*val[z],n)
            def A(u,w):
                return (minus[plus[mul[b][u]][mul[y][w]]],
                        plus[mul[x][u]][mul[b][w]])
            cyc = {a for a in vectors if A(*a)==(0,0)}
            bd = {(minus[f],minus[g]) for f,g in (A(*a) for a in vectors)}
            assert bd <= cyc
            for e in range(n+1):
                if cyc <= bd:
                    break
                cyc = {(p*u % (p**n),p*w % (p**n)) for u,w in cyc}
            assert e <= v
            for m,jets in pool.items():
                assert (jet in jets) == (e==v or m<=n+e), (p,n,i,jet,m,v,e)
            kind = 'zero' if v==n else ('inner' if v<min(val[x],val[y]) else 'outer')
            counts[kind] += 1
            counts['cutoff' if e<v else 'through2N'] += 1
        print(p,n,i,len(pool[n]),*[counts[key] for key in
                                    ['outer','inner','zero','cutoff','through2N']])


if __name__ == '__main__':
    print('p N i jets outer inner zero cutoff through2N')
    for p in (2,3):
        for n in (1,2,3):
            test(p,n)

