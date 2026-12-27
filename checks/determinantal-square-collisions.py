"""Enumerate small square Smith profiles, including length-zero summands."""
from collections import defaultdict
from itertools import combinations_with_replacement


def check():
    total = collisions = 0
    for n_mod in range(1, 8):
        for size in range(2, 8):
            for rank in range(1, size):
                outcomes = defaultdict(set)
                for orders in combinations_with_replacement(range(n_mod + 1), size):
                    if sum(orders[: rank + 1]) < n_mod:
                        continue
                    total += 1
                    lengths = tuple(
                        a + min(n_mod, sum((orders[:j] + orders[j + 1 :])[:rank])) - n_mod
                        for j, a in enumerate(orders)
                    )
                    outcomes[lengths].add(orders[rank] == n_mod)
                for lengths, branches in outcomes.items():
                    s = lengths[rank]
                    actual = len(branches) == 2
                    expected = (
                        s <= n_mod - 2
                        and lengths == (0,) * (rank - 1) + (s,) * (size - rank + 1)
                    )
                    assert actual == expected, (n_mod, size, rank, lengths, branches)
                    collisions += actual
    assert (total, collisions) == (41460, 441)
    print(f"{total:,} valid Smith profiles; {collisions} ambiguous profiles, all classified.")


if __name__ == "__main__":
    check()
