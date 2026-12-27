"""Finite controls for the rank-one paper proof, not a Lean verification."""
from itertools import combinations_with_replacement

tested = strict = collisions = 0
for n in range(1, 11):
    for rows in range(2, 6):
        for cols in range(rows, 7):
            groups = {}
            for a in combinations_with_replacement(range(n + 1), rows):
                if a[0] + a[1] < n:
                    continue
                q = a[0] + a[1] - n
                padded = (*a, *((n,) * (cols - rows)))
                lengths = (q, *(a[0] + x - n for x in padded[1:]))
                arc = a[1] == n
                assert min(lengths) == q and max(lengths) <= a[0]
                assert arc == (a[0] == q)
                groups.setdefault(lengths, set()).add(arc)
                tested += 1
                if cols > rows:
                    strict += 1
                    assert max(lengths) == a[0]
                    assert arc == (max(lengths) == q)
            for lengths, flags in groups.items():
                ambiguous = len(flags) == 2
                assert ambiguous == (
                    cols == rows and len(set(lengths)) == 1 and lengths[0] <= n - 2
                )
                collisions += ambiguous
assert (tested, strict, collisions) == (6209, 3994, 180)
print(f"{tested} Smith profiles; {strict} strict rectangular; {collisions} square collision patterns.")
