"""Check the odd Type-A formula over F₂ by raw homology and finite lifting."""
from functools import lru_cache
from itertools import product


def mul(a, b, n):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out & ((1 << n) - 1)


def power(x, d, n):
    r = 1
    for _ in range(d):
        r = mul(r, x, n)
    return r


def val(x, n):
    return (x & -x).bit_length() - 1 if x else n


def action(matrix, pair, n):
    a, b, c, d = matrix
    x, y = pair
    return mul(a, x, n) ^ mul(b, y, n), mul(c, x, n) ^ mul(d, y, n)


def exponent(cycles, boundaries, n):
    mask = (1 << n) - 1
    return next(d for d in range(n+1)
                if all(((x << d) & mask, (y << d) & mask) in boundaries
                       for x, y in cycles))


@lru_cache(None)
def possible_products(x, y, n, m):
    return {mul(a, b, m)
            for a in range(x, 1 << m, 1 << n)
            for b in range(y, 1 << m, 1 << n)}


def extends(x, y, z, n, m, d):
    values = possible_products(x, y, n, m)
    return any(power(c, d, m) in values
               for c in range(z, 1 << m, 1 << n))


def check(n, i):
    ring = range(1 << n)
    pairs = list(product(ring, repeat=2))
    results = [0, 0]
    for x, y, z in product(ring, repeat=3):
        if mul(x, y, n) != power(z, 2*i+1, n):
            continue
        a, b = power(z, i, n), power(z, i+1, n)
        cycles = [v for v in pairs if action((b, y, x, a), v, n) == (0, 0)]
        source_bd = {action((a, y, x, b), v, n) for v in pairs}
        target_bd = {action((b, y, x, a), v, n) for v in pairs}
        L = exponent(cycles, source_bd, n)
        Q = exponent([(mul(z, v, n), w) for v, w in cycles], target_bd, n)
        u = min(val(x, n), val(y, n))
        if Q+u <= 2*L:
            # Check the finite horizon, not an infinite condition by enumeration.
            assert extends(x, y, z, n, n+u, 2*i+1)
            results[0] += 1
        else:
            cutoff = n+2*L-Q
            assert extends(x, y, z, n, cutoff, 2*i+1)
            assert not extends(x, y, z, n, cutoff+1, 2*i+1)
            results[1] += 1
    return results


if __name__ == "__main__":
    total = 0
    for n, i in product(range(1, 5), range(1, 4)):
        r = check(n, i)
        print(n, i, *r)
        total += sum(r)
    print(f"Checked {total} jets with raw homology and literal finite extensions.")
