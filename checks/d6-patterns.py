"""Finite-field checks for the split D6 coefficient and minimum-length claims."""
from collections import defaultdict
from itertools import product


def field(p, quadratic=False):
    if not quadratic:
        return p, lambda a, b: (a + b) % p, lambda a, b: (a * b) % p
    # F_9 = F_3[i]/(i^2+1), with a+3b encoding a+b*i.
    assert p == 3
    def add(a, b):
        return (a % p + b % p) % p + p * ((a // p + b // p) % p)

    def mul(a, b):
        x, y = a % p, a // p
        u, v = b % p, b // p
        return (x*u-y*v) % p + p * ((x*v+y*u) % p)

    return p*p, add, mul


def check_field(p, quadratic=False):
    q, add, mul = field(p, quadratic)
    squares = {mul(a, a) for a in range(1, q)}
    by_omitted = [defaultdict(set) for _ in range(3)]
    for c1, c2 in product(range(1, q), repeat=2):
        c3 = add(c2, mul(2, mul(c1, c1)))
        if not c3:
            continue
        square = mul(mul(c1, c2), c3) in squares
        for i, ci in enumerate((c1, c2, c3)):
            by_omitted[i][ci].add(square)
    sufficient = tuple(
        i+1 for i, lookup in enumerate(by_omitted)
        if all(len(value) == 1 for value in lookup.values())
    )
    assert sufficient == {3: (1,), 5: (2, 3)}.get(q, ()), q
    return q, sufficient


def check_F9_arrows():
    _, add, mul = field(3, True)
    squares = {mul(a, a) for a in range(1, 9)}
    order = (2, 4, 4)
    N = 5
    # Entries record (t-degree, coefficient) in each target.
    def arrow(v, i, j):
        k = 3-i-j
        return ((None, (order[j]+order[k]-N, v[k])),
                ((N-order[i], 1), None))
    controls = [
        ((1, 2, 1), (1, 3, 5)),
        ((3, 4, 5), (1, 4, 3)),
        ((3, 4, 5), (1, 3, 5)),
    ]
    for k, (good, bad) in enumerate(controls):
        i, j = (a for a in range(3) if a != k)
        assert arrow(good, i, j) == arrow(bad, i, j)
        assert arrow(good, j, i) == arrow(bad, j, i)
        for v, liftable in ((good, True), (bad, False)):
            assert v[2] == add(v[1], mul(2, mul(v[0], v[0])))
            assert (mul(mul(v[0], v[1]), v[2]) in squares) == liftable
            cycle = [arrow(v, a, b) for a, b in ((0, 1), (1, 2), (2, 0))]
            assert sum(A[0][1][0]+A[1][0][0] for A in cycle) == sum(order)
            lead = 1
            for A in cycle:
                lead = mul(lead, mul(2, A[0][1][1]))  # determinant sign
            assert mul(2, lead) == mul(mul(v[0], v[1]), v[2])


def check_minima():
    first = {}
    for N in range(1, 11):
        for a, b, c in product(range(1, N), repeat=3):
            H = a+b+c
            if H < 2*N or H % 2:
                continue
            pattern = 1 if b == c < 2*a else 2 if b == 2*a < c else                 3 if c == 2*a < b else 4 if b == c == 2*a else 0
            if pattern and pattern not in first:
                first[pattern] = (N, a, b, c)
    assert first == {1: (3, 2, 2, 2), 2: (8, 3, 6, 7),
                     3: (8, 3, 7, 6), 4: (5, 2, 4, 4)}


if __name__ == "__main__":
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        print(check_field(p))
    print(check_field(3, True))
    check_F9_arrows()
    check_minima()
    print("D6 coefficient collisions, arrow matrices and order minima: PASS")
