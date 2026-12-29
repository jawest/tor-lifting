"""Exact polynomial/rational-function replay for the 4N-2 repairs in §14.
Self-contained Python 3, zero external packages, zero truncation.
Includes an independent dense-convolution verifier clearing all denominators.
"""
from collections import Counter
from itertools import product
import random

# Global field size q in {2, 3, 4, 5}, jet length N, pivot a = N - 1, J = 2N - 1, M = 4N - 2.
q = 2
N = 4
a = 3
J = 7
M = 14


def plus(x, y):
    return (x ^ y) if q == 4 else (x + y) % q


def neg(x):
    return x if q == 4 else (-x) % q


def mulc(x, y):
    if q != 4:
        return (x * y) % q
    c = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return c ^ 7 if c & 4 else c


def invc(x):
    assert x != 0
    for j in range(1, q):
        if mulc(j, x) == 1:
            return j
    raise ValueError(x)


def add(*args):
    z = {}
    for p in args:
        for i, c in p.items():
            z[i] = plus(z.get(i, 0), c)
    return {i: c for i, c in z.items() if c}


def mul(p, r):
    return add(*({i + j: mulc(c, b) for i, c in p.items()} for j, b in r.items()))


def T(d, c=1):
    return {d: c} if c else {}


def divide(n, d):
    assert d
    n = n.copy()
    r = {}
    b = max(d)
    c = invc(d[b])
    while n and max(n) >= b:
        h = max(n) - b
        v0 = mulc(n[h + b], c)
        r[h] = v0
        for i, x in d.items():
            z = plus(n.get(i + h, 0), neg(mulc(x, v0)))
            if z:
                n[i + h] = z
            else:
                n.pop(i + h, None)
    return r, n


def reducepair(n, d):
    if not n:
        return {}, T(0)
    if d == T(0):
        return n, d
    u, w = n, d
    while w:
        u, w = w, divide(u, w)[1]
    n, rem = divide(n, u)
    assert not rem
    d, rem = divide(d, u)
    assert not rem
    c = invc(d[max(d)])
    return mul(n, T(0, c)), mul(d, T(0, c))


class Rat:
    __slots__ = ("n", "d")

    def __init__(self, n, d=None):
        assert d is None or d
        self.n, self.d = reducepair(n, T(0) if d is None else d)

    def __add__(self, other):
        if not self.n:
            return other
        if not other.n:
            return self
        if self.d == other.d:
            return Rat(add(self.n, other.n), self.d)
        return Rat(add(mul(self.n, other.d), mul(self.d, other.n)), mul(self.d, other.d))

    def __neg__(self):
        return Rat({i: neg(x) for i, x in self.n.items()}, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not self.n or not other.n:
            return O
        if self.n == self.d:
            return other
        if other.n == other.d:
            return self
        return Rat(mul(self.n, other.n), mul(self.d, other.d))

    def __truediv__(self, other):
        assert other.n
        return Rat(mul(self.n, other.d), mul(self.d, other.n))

    def __eq__(self, other):
        return mul(self.n, other.d) == mul(self.d, other.n)

    def v(self):
        return min(self.n) - min(self.d) if self.n else 10**6


def t(i, c=1):
    return Rat(T(i, c))


O = Rat({})
I = t(0)


def va(*L):
    return tuple(sum(vec, O) for vec in zip(*L))


def sc(c, vec):
    return tuple(c * x for x in vec)


def sub(u, w):
    return va(u, sc(-I, w))


def dot(u, w):
    return sum((x * y for x, y in zip(u, w)), O)


def mv(A, vec):
    return va(*(sc(c, col) for c, col in zip(vec, A)))


def v(u):
    return min((x.v() for x in u), default=10**6)


def unit(n, i):
    return tuple(I if j == i else O for j in range(n))


def flat(A):
    return tuple(y for x in A for y in x)


def mulprod(X, B, P, w):
    return [va(mv(X, b), sc(s, p)) for b, s, p in zip(B, w, P)]


def rad(X, B, P, w, G):
    return [sub(g, y) for g, y in zip(G, mulprod(X, B, P, w))]


def inv2(r0, r1):
    a0, b0 = r0
    c0, d0 = r1
    det = a0 * d0 - b0 * c0
    return (d0 / det, -c0 / det), (-b0 / det, a0 / det)


def trans2(A, B):
    return [va(x, y) for x, y in zip(A, B)]


def assert_jets(old, new):
    for Xo, Xn in zip(old[:3], new[:3]):
        for x, y in zip(Xo, Xn):
            assert v(sub(x, y)) >= N and v(y) >= 0
    for x, y in zip(old[3], new[3]):
        assert (x - y).v() >= N and y.v() >= 0


# Independent dense-convolution verifier (clears all denominators).
def dense(p):
    if not p:
        return 0, [0]
    return min(p), [p.get(j, 0) for j in range(min(p), max(p) + 1)]


def times_ind(x, y):
    if q == 4:
        return 1 + (x + y - 2) % 3 if x * y else 0
    return (x * y) % q


def acc_ind(x, y):
    return (x ^ y) if q == 4 else (x + y) % q


def conv(A, B):
    l0, a0 = A
    r0, b0 = B
    z = [0] * (len(a0) + len(b0) - 1)
    for i, x in enumerate(a0):
        if x:
            for j, y in enumerate(b0):
                if y:
                    z[i + j] = acc_ind(z[i + j], times_ind(x, y))
    return l0 + r0, z


def independent(X, B, P, w, G):
    for i in range(4):
        for j in range(3):
            terms = [(X[c][j], B[i][c]) for c in range(3)] + [
                (P[i][j], w[i]),
                (G[i][j], t(0, neg(1))),
            ]
            ds = [conv(dense(x.d), dense(y.d)) for x, y in terms]
            s = {}
            for k, (x, y) in enumerate(terms):
                z = conv(dense(x.n), dense(y.n))
                for u, d0 in enumerate(ds):
                    if k != u:
                        z = conv(z, d0)
                start, coeffs = z
                for r, val0 in enumerate(coeffs):
                    s[start + r] = acc_ind(s.get(start + r, 0), val0)
            assert not any(s.values())


def verify_lift(old, new, G, expected_err=None):
    err_ord = min(v(sub(x, y)) for x, y in zip(mulprod(*old), G))
    if expected_err is not None:
        assert err_ord == expected_err, f"got err_ord={err_ord}, expected {expected_err}"
    else:
        assert err_ord >= M
    assert_jets(old, new)
    assert mulprod(*new) == G
    independent(*new, G)


def coord(U, y):
    i = 0 if U[0].v() <= U[1].v() else 1
    return y[i], y[1 - i] - y[i] * U[1 - i] / U[i]


def pi_row(U):
    """Primitive transverse functional pi such that pi . U = 0."""
    i = 0 if U[0].v() <= U[1].v() else 1
    if i == 0:
        return (-U[1] / U[0], I)
    return (I, -U[0] / U[1])


def lead(x):
    if not x.n:
        return 0
    return mulc(x.n[min(x.n)], invc(x.d[min(x.d)]))


def res0(x):
    """Coefficient of t^0 for integral x."""
    assert x.v() >= 0
    return lead(x) if x.v() == 0 else 0


def smith(cols, b, k):
    """DVR Gaussian elimination stopping on entries in t^k.
    Note: allows v(b) == k - 1 (returns integral x with v(x) >= 0).
    """
    assert v(b) >= k - 1
    n = len(cols)
    x = (O,) * n
    data = [(col, unit(n, i)) for i, col in enumerate(cols)]
    piv = []
    while data:
        h = min(v(col) for col, _ in data)
        if h >= k:
            break
        l = next(l for l, (col, _) in enumerate(data) if v(col) == h)
        col, r = data.pop(l)
        i = next(i for i, c in enumerate(col) if c.v() == h)
        piv.append(i)
        if b[i].n:
            fac = b[i] / col[i]
            x = va(x, sc(fac, r))
            b = sub(b, sc(fac, col))
        data = [
            (sub(u, sc(u[i] / col[i], col)), sub(wv, sc(u[i] / col[i], r)))
            if u[i].n
            else (u, wv)
            for u, wv in data
        ]
    assert v(x) >= 0 and v(b) >= k - 1
    if len(piv) == len(b):
        assert not any(c.n for c in b)
    for u, y in data:
        assert v(y) == 0 and mv(cols, y) == u and v(u) >= k
    return piv, x, [y for _, y in data]


def weights(active):
    if not active or v(flat(active)) >= N:
        return ((I, O), (O, I)), (0, 0)
    u = min(active, key=v)
    i = 0 if u[0].v() == v(u) else 1
    y = unit(2, i)
    z = sub(unit(2, 1 - i), sc(u[1 - i] / u[i], y))
    h = tuple(max(0, N - min(dot(w0, d).v() for d in active)) for w0 in (y, z))
    assert sum(c > 0 for c in h) <= len(active)
    return (y, z), h


def finish_top(X, B, P, w, G, first):
    # Assumes X[0] == (t^a, 0, 0) and X[1][0] == X[2][0] == 0
    b = [((G[i][0] - w[i] * P[i][0]) / t(a),) + B[i][1:] for i in range(4)]
    out = [X, b, P, w]
    assert_jets(first, out)
    assert v(flat(rad(*out, G))) >= M
    return out


stats = Counter()


def simple_4n2(X, B, P, w, G):
    """Weak-row repair at M = 4N - 2 when lambda = nu(H) <= 2N - 2."""
    stats["simple_lam<=2N-2"] += 1
    E = rad(X, B, P, w, G)
    assert v(flat(E)) >= M
    b = [*B]
    p = [*P]
    s = [*w]
    j = min((1, 2), key=lambda c: v(X[c][1:]))
    lam = v(X[j][1:])
    assert lam <= 2 * N - 2
    i = 1 if X[j][1].v() <= X[j][2].v() else 2
    k = 3 - i

    def proj(z):
        return z[k] - X[j][k] * z[i] / X[j][i]

    for m0 in range(4):
        y = proj(E[m0])
        u = proj(P[m0])
        d = N + max(a, lam)
        assert d <= 3 * N - 2
        if w[m0].v() <= d:
            p[m0] = va(P[m0], sc(y / w[m0], unit(3, k)))
        elif u.v() < N:
            s[m0] = w[m0] + y / u
        else:
            p[m0] = va(P[m0], sc(t(N) - u, unit(3, k)))
            s[m0] = (w[m0] * u + y) / t(N)
        err = va(E[m0], sc(w[m0], P[m0]), sc(-s[m0], p[m0]))
        assert proj(err) == O
        b[m0] = va(B[m0], sc(err[0] / t(a), unit(3, 0)), sc(err[i] / X[j][i], unit(3, j)))
    return [X, b, p, s]


def solve_r_linear(mat, rhs):
    """Solve mat * c = rhs over R = k[[t]] assuming mat is surjective mod t
    (i.e. m_rows <= n_cols and mat has rank m_rows over k).
    Returns (particular_sol, kernel_basis_over_R).
    """
    m_rows = len(mat)
    if m_rows == 0:
        return None, None
    n_cols = len(mat[0])
    # Augment with column tracking over R
    cols = [tuple(mat[r][c] for r in range(m_rows)) for c in range(n_cols)]
    x = (O,) * n_cols
    b = tuple(rhs)
    data = [(col, unit(n_cols, i)) for i, col in enumerate(cols)]
    piv_rows = []
    for _ in range(m_rows):
        # Must find a unit entry!
        found = None
        for l, (col, _) in enumerate(data):
            for r in range(m_rows):
                if r not in piv_rows and col[r].v() == 0:
                    found = (l, r)
                    break
            if found is not None:
                break
        if found is None:
            return None, None
        l, r = found
        col, rv = data.pop(l)
        piv_rows.append(r)
        if b[r].n:
            fac = b[r] / col[r]
            x = va(x, sc(fac, rv))
            b = sub(b, sc(fac, col))
        data = [
            (sub(u, sc(u[r] / col[r], col)), sub(wv, sc(u[r] / col[r], rv)))
            if u[r].n
            else (u, wv)
            for u, wv in data
        ]
    assert all(c == O for c in b)
    for u, y in data:
        assert all(c == O for c in u)
    return x, [y for _, y in data]


def solve_4n2(X, B, P, w, G, first=None, depth=0):
    """Exact 4N - 2 solver implementing Theorem 1 (all r1 >= 1) and Theorem 2 (r1 = 0 coupled move)."""
    if first is None:
        first = [X, B, P, w]
    assert depth <= 6
    X, B, P, w = finish_top(X, B, P, w, G, first)
    if v(flat([X[1][1:], X[2][1:]])) <= 2 * N - 2:
        return simple_4n2(X, B, P, w, G)

    # Pre-activation: labels with v(w) > J and v(U) >= N.
    # If v(p_i) >= 1, we can even pre-activate to t^(J-1) = t^(2N-2) (de-tightening!).
    w = list(w)
    P = list(P)
    for i in range(4):
        if w[i].v() > J and v(P[i][1:]) >= N:
            target_ord = J - 1 if P[i][0].v() >= 1 else J
            P[i] = (P[i][0],) + sc(w[i] / t(target_ord), P[i][1:])
            w[i] = t(target_ord)
            stats["preact_detight" if target_ord == J - 1 else "preact"] += 1
        elif w[i].v() == J and v(P[i][1:]) >= N and P[i][0].v() >= 1:
            # De-tighten already-active invisible-U label with non-unit p_i!
            P[i] = (P[i][0],) + sc(w[i] / t(J - 1), P[i][1:])
            w[i] = t(J - 1)
            stats["detight_invis_nonunit_p"] += 1
    X, B, P, w = finish_top(X, B, P, w, G, first)
    E = rad(X, B, P, w, G)

    A = [i for i in range(4) if w[i].v() <= J]
    R_in = [i for i in range(4) if i not in A]
    m = len(R_in)
    if m == 0:
        stats["all_active"] += 1
        return [X, B, [(p[0], p[1] + r[1] / s, p[2] + r[2] / s) for p, s, r in zip(P, w, E)], w]

    D = [b[1:] for b in B]
    U = [p[1:] for p in P]
    # Uniform active row lattice L_A = {l in R^(1x2) : l D_k in t^N R for all k in A}:
    # guarantees l_j D_k in t^N R whenever h_j == 0, so zeroing out is always legal!
    F_rows, h = weights([D[k] for k in A])
    dual = inv2(*F_rows)
    assert all(dot(F_rows[r], dual[j]) == unit(2, r)[j] for r in range(2) for j in range(2))

    # Zero out weight-zero components of D_k for active k (always legal: l_j D_k in t^N R!).
    B = list(B)
    P = list(P)
    for j in range(2):
        if h[j] == 0:
            for k in A:
                c_jk = dot(F_rows[j], D[k])
                if c_jk.n:
                    assert c_jk.v() >= N
                    delta_Dk = sc(-c_jk, dual[j])
                    B[k] = (B[k][0], B[k][1] + delta_Dk[0], B[k][2] + delta_Dk[1])
                    spill = mv([X[1][1:], X[2][1:]], delta_Dk)
                    P[k] = (P[k][0], P[k][1] - spill[0] / w[k], P[k][2] - spill[1] / w[k])
                    stats["zeroed_h0_active"] += 1
    X, B, P, w = finish_top(X, B, P, w, G, first)
    E = rad(X, B, P, w, G)
    D = [b[1:] for b in B]
    U = [p[1:] for p in P]

    S = [sc(t(hk), row) for row, hk in zip(F_rows, h)]

    def DZ(x):
        return [va(*(sc(S[j][k], x[2 * j : 2 * j + 2]) for j in range(2))) for k in range(2)]

    def lin(x):
        Y = DZ(x)
        return flat([coord(U[i], va(mv(Y, D[i]), sc(x[4 + k], U[i]))) for k, i in enumerate(R_in)])

    cols = [lin(unit(4 + m, j)) for j in range(4 + m)]
    rhs = flat([coord(U[i], sc(I / t(J), E[i][1:])) for i in R_in])
    piv, part, free = smith(cols, rhs, 2 * N)
    miss = [i for i in range(2 * m) if i not in piv]
    delta = len(miss)
    assert all(i % 2 == 1 for i in miss)

    def apply(x, scale_down=False):
        Y = DZ(x)
        sh = t(J - 1) if scale_down else t(J)
        Xn = [
            X[0],
            (O,) + va(X[1][1:], sc(sh, Y[0])),
            (O,) + va(X[2][1:], sc(sh, Y[1])),
        ]
        Pn = list(P)
        wn = list(w)
        for k in A:
            yk = sub(E[k][1:], sc(sh, mv(Y, D[k])))
            assert v(yk) >= N + w[k].v()
            Pn[k] = (P[k][0],) + va(P[k][1:], sc(I / w[k], yk))
        for k_idx, i in enumerate(R_in):
            wn[i] = w[i] + sh * x[4 + k_idx]
        return finish_top(Xn, B, Pn, wn, G, first)

    # 1. Surjective
    if delta == 0:
        stats["surjective"] += 1
        out = apply(part)
        assert mulprod(*out) == G
        return out

    # 2. Unit x_i in free -> activate!
    for z in free:
        if v(z[4:]) == 0:
            stats["new_active"] += 1
            return solve_4n2(*apply(z), G, first, depth + 1)

    # 3. Unit Y_j at h_j == 0 with Y_r in t R^2 for all h_r > 0 -> scale down by t to drop nu(H') = 2N - 2!
    # Search mod t combinations of free for any z with unit Y_j (h_j == 0) and legal active spill at t^(J-1)!
    for cf in product(range(q), repeat=len(free)):
        if not any(cf):
            continue
        z = (O,) * (4 + m)
        for c, zv in zip(cf, free):
            if c:
                z = va(z, sc(t(0, c), zv))
        if not any(h[j] == 0 and v(z[2 * j : 2 * j + 2]) == 0 for j in range(2)):
            continue
        Y = DZ(z)
        if all(v(mv(Y, D[k])) + (J - 1) >= N + w[k].v() for k in A):
            stats["h0_scale_down_to_2N-2"] += 1
            return solve_4n2(*apply(z, scale_down=True), G, first, depth + 1)

    # 4. Residual case: free mod t injects into {Y_r mod t : h_r > 0}!
    gaps = [R_in[j // 2] for j in miss]
    assert 4 - m + delta == len(free) <= 2 * sum(c > 0 for c in h) <= 2 * min(2, 4 - m)

    def finish_gaps(Xn, Bn, Pn, wn, gap_list):
        En = rad(Xn, Bn, Pn, wn, G)
        WW = [sc(I / t(J), Xn[1][1:]), sc(I / t(J), Xn[2][1:])]
        Bn = list(Bn)
        Pn = list(Pn)
        wn = list(wn)
        for i in range(4):
            if i not in gap_list:
                assert En[i] == (O, O, O)
                continue
            if wn[i].v() <= 3 * N - 2:
                # Direct U_i absorption!
                Pn[i] = (Pn[i][0], Pn[i][1] + En[i][1] / wn[i], Pn[i][2] + En[i][2] / wn[i])
                stats["direct_U_gap"] += 1
                continue
            c0, d_res = coord(U[i], sc(I / t(J), En[i][1:]))
            assert c0 == O and d_res.v() >= 2 * N - 1
            need = N if d_res.v() >= 2 * N else N - 1
            j = next(
                (j for j in range(2) if h[j] > 0 and coord(U[i], mv(WW, dual[j]))[1].v() <= need),
                None,
            )
            if j is None:
                return None
            xx, yy = coord(U[i], mv(WW, dual[j]))
            step = d_res / yy
            assert step.v() >= N
            Bn[i] = (Bn[i][0], Bn[i][1] + step * dual[j][0], Bn[i][2] + step * dual[j][1])
            wn[i] = wn[i] - t(J) * step * xx / coord(U[i], U[i])[0]
        return finish_top(Xn, Bn, Pn, wn, G, first)

    # 4a. First try standard residue choice (succeeds unconditionally whenever h_r <= N - 1, i.e. Theorem 1,
    #     and also whenever h_2 <= N - 1 suffices in (1,1,2,4), (2,1,2,3), (2,2,2,4)!).
    for cf in product(range(q), repeat=len(free)):
        x = part
        for c, zv in zip(cf, free):
            if c:
                x = va(x, sc(t(0, c), zv))
        Xn, Bn, Pn, wn = apply(x)
        out = finish_gaps(Xn, Bn, Pn, wn, gaps)
        if out is not None:
            stats[f"std_res({m},{delta},{h})"] += 1
            return out

    # 4b. Theorem 2: Coupled Active-Parallel Move (for h_r == N)!
    J_N = [r for r in range(2) if h[r] == N]
    assert J_N, "Theorem 1 guarantees std_res succeeds whenever max(h) <= N - 1!"
    non_JN_pos = [r for r in range(2) if 0 < h[r] < N]

    # Build basis of F_N = {z in free : Y_r in t R^2 for r in non_JN_pos},
    # and complementary basis F_low (for r in non_JN_pos, applied without t^(-1) scaling!).
    # Split free over R using mod-t elimination on the coordinates Y_r (r in non_JN_pos).
    if non_JN_pos:
        # Express Y_r (r in non_JN_pos) rows over k[[t]]
        proj_mat = []
        for r in non_JN_pos:
            proj_mat.append([z[2 * r] for z in free])
            proj_mat.append([z[2 * r + 1] for z in free])
        # Find maximal unit-pivot subset of columns (these go to F_low); remaining kernel over R + t*pivots span F_N!
        n_f = len(free)
        cols_p = [tuple(proj_mat[row][c] for row in range(len(proj_mat))) for c in range(n_f)]
        data = [(col, unit(n_f, i)) for i, col in enumerate(cols_p)]
        piv_rows = []
        F_low_vecs = []
        while data:
            found = None
            for l, (col, _) in enumerate(data):
                for rr in range(len(proj_mat)):
                    if rr not in piv_rows and col[rr].v() == 0:
                        found = (l, rr)
                        break
                if found is not None:
                    break
            if found is None:
                break
            l, rr = found
            col, rv = data.pop(l)
            piv_rows.append(rr)
            F_low_vecs.append(va(*(sc(c, zv) for c, zv in zip(rv, free))))
            data = [
                (sub(u, sc(u[rr] / col[rr], col)), sub(wv, sc(u[rr] / col[rr], rv)))
                if u[rr].n
                else (u, wv)
                for u, wv in data
            ]
        F_N_vecs = [va(*(sc(c, zv) for c, zv in zip(wv, free))) for _, wv in data]
    else:
        F_low_vecs = []
        F_N_vecs = list(free)

    # Identify tight active labels T: v(w_k) == 2N - 1 and some r in J_N has v(l_r D_k) == 0.
    # (If T_act is empty -- e.g. all active v(w_k) <= 2N - 2 -- then every z in F_N_vecs is slack!)
    T_act = [
        k
        for k in A
        if w[k].v() == J and any(dot(F_rows[r], D[k]).v() == 0 for r in J_N)
    ]
    if any(v(U[k]) >= N for k in T_act) or not F_N_vecs:
        return None

    # For each combo of F_low_vecs (applied at t^J, not divided by t), try exact R-lift on F_N_vecs!
    for cf_low in product(range(q), repeat=len(F_low_vecs)):
        x_base = part
        for c, zv in zip(cf_low, F_low_vecs):
            if c:
                x_base = va(x_base, sc(t(0, c), zv))
        Y_base = DZ(x_base)
        # Build R-linear system Lambda_act(c) = rhs_act for z = sum c_u F_N_vecs[u] (scaled by t^(J - 1)):
        # Keep maximal mod-t independent rows of Lambda_act; any row already 0 mod t leaves transverse
        # spill in t^(3N-1) R, absorbed into U_k whenever v(w'_k) == 2N - 1!
        full_rows = []
        full_rhs = []
        for k in T_act:
            pik = pi_row(U[k])
            row_k = [dot(pik, sc(I / t(N), mv(DZ(zv), D[k]))) for zv in F_N_vecs]
            res_k = sub(E[k][1:], sc(t(J), mv(Y_base, D[k])))
            rhs_k = dot(pik, sc(I / t(3 * N - 2), res_k))
            assert rhs_k.v() >= 1
            full_rows.append((k, row_k, rhs_k))
        # Select maximal mod-t linearly independent subset of rows
        ind_rows = []
        ind_rhs = []
        ind_k = set()
        # Greedy row-echelon mod t
        echelon = []
        for k, row_k, rhs_k in full_rows:
            r_mod = [res0(c) for c in row_k]
            for piv_col, e_row in echelon:
                if r_mod[piv_col]:
                    fac = r_mod[piv_col]
                    r_mod = [plus(a0, neg(mulc(fac, b0))) for a0, b0 in zip(r_mod, e_row)]
            piv_col = next((idx for idx, val0 in enumerate(r_mod) if val0), None)
            if piv_col is not None:
                inv_p = invc(r_mod[piv_col])
                echelon.append((piv_col, [mulc(inv_p, x0) for x0 in r_mod]))
                ind_rows.append(row_k)
                ind_rhs.append(rhs_k)
                ind_k.add(k)
        if ind_rows:
            c_part, c_ker = solve_r_linear(ind_rows, ind_rhs)
            if c_part is None:
                continue
        else:
            c_part = (O,) * len(F_N_vecs)
            c_ker = [unit(len(F_N_vecs), u) for u in range(len(F_N_vecs))]
        # Every combo c = c_part + sum mu_u c_ker[u] gives EXACT Delta U_k == 0 on all k in ind_k!
        for mu in product(range(q), repeat=len(c_ker)):
            c_tot = c_part
            for m_val, kv in zip(mu, c_ker):
                if m_val:
                    c_tot = va(c_tot, sc(t(0, m_val), kv))
            z_sol = va(*(sc(c, zv) for c, zv in zip(c_tot, F_N_vecs)))
            Y_z = DZ(z_sol)
            Xn = [
                X[0],
                (O,) + va(X[1][1:], sc(t(J), Y_base[0]), sc(t(J - 1), Y_z[0])),
                (O,) + va(X[2][1:], sc(t(J), Y_base[1]), sc(t(J - 1), Y_z[1])),
            ]
            Pn = list(P)
            wn = list(w)
            ok_act = True
            for k in A:
                res_k = sub(E[k][1:], va(sc(t(J), mv(Y_base, D[k])), sc(t(J - 1), mv(Y_z, D[k]))))
                if k in T_act:
                    dom = 0 if U[k][0].v() <= U[k][1].v() else 1
                    dw_k = res_k[dom] / U[k][dom]
                    if dw_k.v() < 2 * N - 1:
                        ok_act = False
                        break
                    rem_k = sub(res_k, sc(dw_k, U[k]))
                    new_wk = w[k] + dw_k
                    if k in ind_k:
                        assert rem_k == (O, O)
                    elif rem_k != (O, O):
                        if not new_wk.n or v(rem_k) < N + new_wk.v():
                            ok_act = False
                            break
                        Pn[k] = (P[k][0],) + va(P[k][1:], sc(I / new_wk, rem_k))
                    wn[k] = new_wk
                else:
                    assert v(res_k) >= N + w[k].v()
                    Pn[k] = (P[k][0],) + va(P[k][1:], sc(I / w[k], res_k))
            if not ok_act:
                continue
            for k_idx, i in enumerate(R_in):
                wn[i] = w[i] + t(J) * x_base[4 + k_idx] + t(J - 1) * z_sol[4 + k_idx]
            Xn, Bn, Pn, wn = finish_top(Xn, B, Pn, wn, G, first)
            if v(flat([Xn[1][1:], Xn[2][1:]])) <= 2 * N - 2:
                stats["coupled_dropped_to_2N-2"] += 1
                return simple_4n2(Xn, Bn, Pn, wn, G)
            out = finish_gaps(Xn, Bn, Pn, wn, gaps)
            if out is not None:
                stats[f"coupled_ok({m},{delta},{h})"] += 1
                return out
    return None


def set_params(q0, N0):
    global q, N, a, J, M
    q = q0
    N = N0
    a = N0 - 1
    J = 2 * N0 - 1
    M = 4 * N0 - 2


def run_theorem1_tests():
    """Verify Theorem 1 (D == 0 mod t, i.e. r1 >= 1) across F_2, F_3, F_4, F_5 and N = 2, 4, 5."""
    e = (I, O, O)
    f = (O, I, O)
    g = (O, O, I)
    o = (O, O, O)
    rng = random.Random(20261229)

    for q0 in (2, 3, 4, 5):
        for N0 in (2, 4, 5):
            set_params(q0, N0)
            # 1. Deterministic Corner A (lambda = 2N - 1, mu = inf, coincident U = (1,0), unit p = 1, r1 = 1)
            X = [(t(a), O, O), (O, t(2 * N - 1), O), o]
            B = [o, (O, t(1), O), (O, O, t(1)), (O, t(1), t(1))]
            P = [(I, I, O)] * 4
            w = [O, O, O, O]
            E = [(O, O, t(M)), o, o, o]
            G = [va(y, er) for y, er in zip(mulprod(X, B, P, w), E)]
            out = solve_4n2(X, B, P, w, G)
            assert out is not None
            verify_lift([X, B, P, w], out, G, M)
            stats["thm1_det_cornerA"] += 1

            # 2. Deterministic all 4 residual tuples with D in t R^(2x4) (h <= N-1)
            for m0, def0 in ((3, 1), (2, 1), (2, 2), (1, 1)):
                if m0 == 3:
                    D = [(O, O), (O, t(1)), (O, t(1)), (t(1), O)]
                elif m0 == 2:
                    D = [(O, O), (O, O) if def0 == 2 else (t(1), O), (t(1), O), (O, t(1))]
                else:
                    D = [(O, O), (t(1), O), (O, t(1)), (t(1), O)]
                X0 = [(t(a), O, O), (O, t(2 * N), O), o]
                B0 = [(O, d[0], d[1]) for d in D]
                P0 = [(I, I, O), f, g, e]
                w0 = [O] * m0 + [t(2 * N - 1)] * (4 - m0)
                E0 = [(O, O, t(M)), (O, O, t(M)) if def0 == 2 else o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_4n2(X0, B0, P0, w0, G0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)
                stats["thm1_det_res"] += 1

            # 3. Deterministic h_2 = 0 active-zeroing + scale-down (r1 = 1, active label with D_k = (t, t^N))
            X0 = [(t(a), O, O), (O, t(2 * N - 1), O), o]
            B0 = [o, (O, O, t(1)), (O, t(1), t(1)), (O, t(1), t(N))]
            P0 = [(I, I, O), (I, I, O), (I, I, O), (I, I, O)]
            w0 = [O, O, O, t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_4n2(X0, B0, P0, w0, G0)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["thm1_det_h0_zero"] += 1

            # 4. Random stress tests for r1 >= 1 (D == 0 mod t), including lam = 2N-1, coincident U, unit p!
            for trial in range(12):
                def rp(k):
                    return t(k, rng.randrange(q)) + t(k + 1, rng.randrange(q))
                sH = rng.choice([2 * N - 2, 2 * N - 1, 2 * N])
                Xr = [(t(a), O, O), (O, rp(sH), rp(sH)), (O, rp(sH), rp(sH))]
                Br = [(rp(rng.choice([0, 1, N])), rp(rng.choice([1, N - 1, N])), rp(rng.choice([1, N - 1, N]))) for _ in range(4)]
                if trial % 2 == 0:
                    Pr = [(I, I, rp(N)) for _ in range(4)]
                else:
                    Pr = [(rp(rng.choice([0, 1, N])), rp(rng.choice([0, 1, N])), rp(rng.choice([0, 1, N]))) for _ in range(4)]
                wr = [rp(rng.choice([2 * N - 1, 2 * N, 3 * N - 1])) if rng.randrange(3) else O for _ in range(4)]
                Er = [(O, rp(M), rp(M)) for _ in range(4)]
                Er[0] = (O, Er[0][1], t(M, rng.randrange(1, q)))
                Gr = [va(y, er) for y, er in zip(mulprod(Xr, Br, Pr, wr), Er)]
                out = solve_4n2(Xr, Br, Pr, wr, Gr)
                assert out is not None
                verify_lift([Xr, Br, Pr, wr], out, Gr)
                stats["thm1_rand"] += 1
    print("Theorem 1 (r1 >= 1) ALL PASSED across F_2, F_3, F_4, F_5 and N = 2, 4, 5!")


def run_theorem2_tests():
    """Verify Theorem 2 (r1 = 0 coupled active-parallel move) across F_2, F_3, F_4, F_5 and N = 4, 5."""
    e = (I, O, O)
    f = (O, I, O)
    g = (O, O, I)
    o = (O, O, O)

    for q0 in (2, 3, 4, 5):
        for N0 in (4, 5):
            set_params(q0, N0)
            X0 = [(t(a), O, O), o, o]

            # 1. (3,1,1,2) with r1 = 0, c_k = 0 AND c_k = N - 1 (tests F_2 exact cancellation Delta U_k = 0!)
            for ck in (0, N - 1):
                B0 = [o, (O, O, I), (O, O, I), (O, I, O)]
                P0 = [(I, I, O), f, g, (I, O, t(ck))]
                w0 = [O, O, O, t(2 * N - 1)]
                E0 = [(O, O, t(M)), o, o, (O, t(M), t(M))]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_4n2(X0, B0, P0, w0, G0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)
                stats[f"thm2_3112_ck={ck}"] += 1

            # 1b. Redundant-active-row case (f, f activates label 1 -> (2,1,2,3) with row_1 == 0 on free!)
            B0 = [o, (O, O, I), (O, O, I), (O, I, O)]
            P0 = [(I, I, O), f, f, (I, O, t(N - 1))]
            w0 = [O, O, O, t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, (O, t(M), t(M))]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_4n2(X0, B0, P0, w0, G0)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["thm2_redundant_act_row"] += 1

            # 2. (3,1,1,2) with invisible U_k and non-unit p_k (de-tightening to v_k' = t^(2N-2)!)
            B0 = [o, (O, O, I), (O, O, I), (O, I, O)]
            P0 = [(I, I, O), f, g, (t(1), O, O)]
            w0 = [O, O, O, t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_4n2(X0, B0, P0, w0, G0)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["thm2_3112_invis_nonunit_p"] += 1

            # 3. (2,2,2,4) with (0, 0) and both active labels visible & transverse, including c_k = N - 1!
            for ck in (0, N - 1):
                B0 = [o, o, (O, I, O), (O, O, I)]
                P0 = [(I, I, O), (I, I, O), (I, O, t(ck)), (I, O, t(ck))]
                w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
                E0 = [(O, O, t(M)), (O, O, t(M)), o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_4n2(X0, B0, P0, w0, G0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)
                stats[f"thm2_2224_00_ck={ck}"] += 1

            # 4. (2,2,2,4) with (0, 1) (h = (N, N-1)) and INVISIBLE active U_k: unconditional over |k| >= 3!
            if q0 >= 3:
                B0 = [o, o, (O, I, O), (O, O, t(1))]
                P0 = [(I, I, O), (I, I, t(1)), (I, O, O), (I, O, O)]
                X_col = [(t(a), O, O), o, (O, t(3 * N - 3), O)]  # forces binary-like offset on Y_2!
                w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
                E0 = [(O, O, t(M)), (O, O, t(M)), o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X_col, B0, P0, w0), E0)]
                out = solve_4n2(X_col, B0, P0, w0, G0)
                assert out is not None
                verify_lift([X_col, B0, P0, w0], out, G0, M)
                stats["thm2_2224_01_q>=3_invis"] += 1

            # 5. (1,1,2,4) with (0, 1) (h = (N, N-1)): unconditional over EVERY field including F_2, even with invisible U_k!
            B0 = [o, (O, I, O), (O, O, t(1)), (O, I, t(1))]
            P0 = [(I, I, O), (I, O, O), (I, O, O), (I, O, O)]
            w0 = [O, t(2 * N - 1), t(2 * N - 1), t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_4n2(X0, B0, P0, w0, G0)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["thm2_1124_01_allfields"] += 1

            # 6. (2,1,2,3) with (0, 0) and independent visible active conditions, including c_k = N - 1!
            for ck in (0, N - 1):
                B0 = [o, (O, I, O), (O, I, O), (O, O, I)]
                P0 = [(I, I, O), f, (I, O, t(ck)), (I, O, t(ck))]
                w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
                E0 = [(O, O, t(M)), o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_4n2(X0, B0, P0, w0, G0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)
                stats[f"thm2_2123_00_ck={ck}"] += 1

            # 7. (2,1,2,3) with (0, 1) and kernel-Y_2 + coupled active-parallel on Y_1!
            B0 = [o, (O, O, t(1)), (O, I, O), (O, O, t(1))]
            P0 = [(I, I, O), f, (I, O, t(N - 1)), (I, I, O)]
            w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_4n2(X0, B0, P0, w0, G0)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["thm2_2123_01_kernelY2"] += 1
    print("Theorem 2 (r1 = 0 coupled move) ALL PASSED across F_2, F_3, F_4, F_5 and N = 4, 5!")


def run_controls():
    """Verify the three explicit boundary controls (failure of Coupled Move I != nonlifting)."""
    o = (O, O, O)

    # --- Control A: Binary F_2 parallel-line collision in (2, 2, 2, 4) at N = 4 ---
    # U_0 = (1, 0), U_1 = (1, t), U_2 = (0, 1), U_3 = (1, 0), D_2 = (1, 0), D_3 = (0, 1), D_0 = D_1 = (0, 0).
    # H = [[t^(3N-3), 0], [0, 0]] (so W_0 d_1 = (t^(N-2), 0), pi_0 W_0 d_1 = 0, pi_1 W_0 d_1 = -t^(N-1)).
    # Over F_3: Coupled Move I succeeds directly (mu_1 = 2)!
    # Over F_2: Coupled Move I fails (mu_1 = 0 misses gap 0, mu_1 = 1 misses gap 1),
    #           YET an explicit P-de-tightening move lifts identically to an exact arc!
    for q0 in (2, 3):
        set_params(q0, 4)
        X0 = [(t(a), O, O), (O, t(3 * N - 3), O), o]
        B0 = [o, o, (O, I, O), (O, O, I)]
        P0 = [(I, I, O), (I, I, t(1)), (I, O, I), (I, I, O)]
        w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
        E0 = [(O, O, t(M)), (O, O, t(M)), o, o]
        G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
        out = solve_4n2(X0, B0, P0, w0, G0)
        if q0 == 3:
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)
            stats["controlA_F3_move1_ok"] += 1
        else:
            assert out is None, "Control A must fail Coupled Move I over F_2!"
            stats["controlA_F2_move1_fails"] += 1
            # Explicit exact arc lift over F_2 via P-de-tightening on label 2!
            # Set v_2' = t^(2N-1) + t^(2N-2) (order 2N-2), P = (-t^(2N-2), 0) (order 2N-2 >= N),
            # H' = [[t^(3N-3), 0], [t^(3N-3) - t^(2N-2), 0]] -> wait: simpler!
            # Just add (-t^(2N-2), 0, -t^(2N-2)) to col 1 of X (kills u_2 * t^(2N-2) on label 2!),
            # PLUS (0, 0, t^(3N-3)) on col 1 of X absorbed by u_{2,3}' = -t^(3N-3)/v_2' = -t^(N-1)/(1+t) -> NO!
            # Need order 3N-2 on col 1 of H? Wait: on label 2, v_2' has order 2N-2, so u_{2,3}' = t^N gives t^(3N-2)!
            # Even better: add (0, 0, t^(3N-3))? No, u_{2,3}' in t^N gives t^(3N-2) with v_2' of order 2N-2!
            # Wait: we want BOTH pi_0 W' d_1 and pi_1 W' d_1 of order <= N-1!
            # With v_2' = t^N (order N!!), X_col1' = X_col1 + (-t^N, 0, t^(2N) - t^N):
            #   Label 2: u_2 v_2' + X_col1' = (t^N, 0, t^N) + (-t^N, 0, t^(2N)-t^N) -> absorb t^(2N) g via u_{2,3}' = -t^N!
            #   Wait: original Label 2 had G_2 = (t^(2N-1), t^(3N-3), t^(2N-1)).
            #   Set v_2' = t^(2N-1) + t^N, u_2' = (1, 0, 1 + t^(2N-3) / (t^(N-1) + 1)) -> order of du = 2N-3 >= N (for N>=3)!
            #   Let's check directly with exact arithmetic!
            v2_new = t(2 * N - 1) + t(N)
            # We want X_col1' = ( -t^N, t^(3N-3), -t^N + t^(3N-3) )!
            # Wait: u_2' v_2' + X_col1' = G_2 = (t^(2N-1), t^(3N-3), t^(2N-1)):
            #   row 0: v2_new - t^N = t^(2N-1) EXACT!
            #   row 1: 0 + t^(3N-3) = t^(3N-3) EXACT!
            #   row 2: u_{2,3}' v2_new + (-t^N + t^(3N-3)) = t^(2N-1)
            #     => (u_{2,3}' - 1) v2_new = -t^(3N-3) => du_{2,3} = -t^(3N-3) / v2_new (order 2N-3 >= N since N=4!)
            X_lift = [
                (t(a), O, O),
                (-t(N), t(3 * N - 3), -t(N) + t(3 * N - 3)),
                o,
            ]
            du23 = -t(3 * N - 3) / v2_new
            assert du23.v() == 2 * N - 3 >= N
            P_lift = [P0[0], P0[1], (I, O, I + du23), P0[3]]
            w_lift = [O, O, v2_new, w0[3]]
            # Now on label 0 and label 1, X_col1' has row 2 = -t^N + t^(3N-3) (ORDER N!!),
            # so pi_0(X_col1'[1:]) has order N, pi_1(X_col1'[1:]) has order N!
            # Solve label 0 and label 1 directly by moving d_{1,i} (order 4N-2 - N = 3N-2 >= N!), v_i, b_i!
            B_lift = list(B0)
            for i in (0, 1):
                c_par, c_tr = coord(P_lift[i][1:], X_lift[1][1:])
                step_i = t(M) / c_tr  # order (4N-2) - N = 3N-2 >= N!
                assert step_i.v() == 3 * N - 2 >= N
                B_lift[i] = (O, step_i, O)
                # Parallel error in lower rows: c_par * step_i (order (3N-3) + (3N-2) = 6N-5)
                w_lift[i] = -c_par * step_i
                # Top row error: (-t^N) * step_i + w_lift[i] (order 4N-2), absorbed by b_i!
                top_err = X_lift[1][0] * step_i + P_lift[i][0] * w_lift[i]
                B_lift[i] = (-top_err / t(a), step_i, O)
            verify_lift([X0, B0, P0, w0], [X_lift, B_lift, P_lift, w_lift], G0, M)
            stats["controlA_F2_exact_lift"] += 1

    # --- Control B: Coincident-line tight active control in (2, 1, 2, 3) at N = 4 over F_2 and F_3 ---
    for q0 in (2, 3):
        set_params(q0, 4)
        X0 = [(t(a), O, O), o, o]
        B0 = [o, (O, I, I), (O, I, O), (O, O, I)]
        P0 = [(I, I, O), (O, I, O), (I, I, O), (I, I, O)]
        w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
        E0 = [(O, O, t(M)), o, o, o]
        G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
        assert solve_4n2(X0, B0, P0, w0, G0) is None, "Control B must fail Coupled Move I!"
        stats[f"controlB_F{q0}_move1_fails"] += 1
        # Exact polynomial lift via opposite-sign active de-tightening!
        v2n = t(2 * N - 1) + t(N)
        v3n = t(2 * N - 1) - t(N)
        X_lift = [
            (t(a), O, O),
            (-t(N), -t(N), -t(3 * N - 2)),
            (t(N), t(N), t(3 * N - 2)),
        ]
        P_lift = [
            P0[0],
            P0[1],
            (I, I, t(3 * N - 2) / v2n),
            (I, I, -t(3 * N - 2) / v3n),
        ]
        # Label 0: D_0 = (0, t^N) -> X_col2 * t^N = (t^(2N), t^(2N), t^(4N-2)); cancel (t^(2N), t^(2N), 0) with v_0 = -t^(2N)!
        B_lift = [(O, O, t(N)), B0[1], B0[2], B0[3]]
        w_lift = [-t(2 * N), O, v2n, v3n]
        verify_lift([X0, B0, P0, w0], [X_lift, B_lift, P_lift, w_lift], G0, M)
        stats[f"controlB_F{q0}_exact_lift"] += 1

    # --- Control B2: Coincident-line f_2 != f_3 compatibility obstruction in mixed (2,1,2,3) at N = 4 over F_2 ---
    # Pure (P, H, v_2, v_3) de-tightening is blocked by the two homogeneous compatibility equations,
    # YET moving Q_2 = t^4 lifts identically to an exact polynomial arc!
    set_params(2, 4)
    X0 = [(t(a), O, O), o, o]
    B0 = [o, (O, I, I), (O, I, O), (O, O, t(1))]
    P0 = [(I, I, O), (O, I, O), (I, I, O), (I, I, t(1))]
    w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]
    E0 = [(O, O, t(M)), o, o, o]
    G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
    assert solve_4n2(X0, B0, P0, w0, G0) is None, "Control B2 must fail Coupled Move I!"
    X_lift = [(t(a), O, t(4)), o, (O, t(9), O)]
    B_lift = [(t(10), O, t(4)), B0[1], B0[2], (t(7), O, t(1))]
    P_lift = list(P0)
    w_lift = [t(13), t(9), t(7), t(7) + t(10)]
    verify_lift([X0, B0, P0, w0], [X_lift, B_lift, P_lift, w_lift], G0, M)
    stats["controlB2_F2_Q2_exact_lift"] += 1

    # --- Control C: Sharp N = 2 witness lands in Theorem 2's excluded boundary, while N = 4 lifts via Q-move! ---
    set_params(2, 2)
    X2 = [(t(1), O, O), o, o]
    B2 = [o, (O, I, O), (O, O, I), (t(1), I, I)]
    P2 = [(O, I, O), (I, O, O), (I, I, O), o]
    w2 = [O, O, O, O]
    E2 = [(O, O, t(6)), o, o, o]
    G2 = [va(y, er) for y, er in zip(mulprod(X2, B2, P2, w2), E2)]
    assert solve_4n2(X2, B2, P2, w2, G2) is None  # genuinely nonlifting at N=2 (H_k(2) = 7)!
    stats["controlC_N2_excluded_ok"] += 1

    for q0 in (2, 3, 4, 5):
        set_params(q0, 4)
        X4 = [(t(a), O, O), o, o]
        B4 = [o, (O, I, O), (O, O, I), (t(a), I, I)]
        P4 = [(O, I, O), (I, O, O), (I, I, O), o]
        w4 = [O, O, O, O]
        E4 = [(O, O, t(M)), o, o, o]
        G4 = [va(y, er) for y, er in zip(mulprod(X4, B4, P4, w4), E4)]
        assert solve_4n2(X4, B4, P4, w4, G4) is None  # excluded by Theorem 2 (invisible U_1 with unit p_1)
        # Explicit Q-move exact lift for all N >= 3:
        # P_g = X[0][2] = t^(N+1); on label 3: u_{3,g} = t^N, v_3 = -t^N cancels P_g * t^(N-1) = t^(2N)!
        # Wait: on label 0, b_0 = t^(3N-3) gives P_g * b_0 = t^(4N-2), and row 0 gets t^(4N-4)!
        # Cancel t^(4N-4) in row 0 of label 0 via D_0 = (t^N, 0) and X_col1 = (-t^(3N-4), 0, 0),
        # absorbed on label 1 via v_1 = t^(3N-4), and on label 3 via db_3 = t^(3N-4)/t^(N-1) = t^(2N-3),
        # with P_g * db_3 = t^(3N-2) absorbed by du_{3,g} = t^(2N-2)!
        X_lift = [(t(a), O, t(N + 1)), (-t(3 * N - 4), O, O), o]
        B_lift = [(t(3 * N - 3), t(N), O), B4[1], B4[2], (t(a) + t(2 * N - 3), I, I)]
        P_lift = [P4[0], P4[1], P4[2], (O, O, t(N) + t(2 * N - 2))]
        w_lift = [O, t(3 * N - 4), O, -t(N)]
        verify_lift([X4, B4, P4, w4], [X_lift, B_lift, P_lift, w_lift], G4, M)
        stats[f"controlC_N4_F{q0}_exact_lift"] += 1
    print("Controls A, B, C ALL PASSED!")


def solve_mixed_2123_offdiag(X, B, P, w, G, r_order):
    """Exact constructive implementation of Theorem 3 in the normalized missing mixed (2,1,2,3) chart:
      - X = diag(t^(N-1), H), H_{1*} in t^(2N-1), H_{2*} in t^(3N-1),
      - E_1 = E_2 = E_3 = 0, E_0 = (0, 0, e_0) with e_0 in t^(4N-2),
      - D_2 = (1, 0), D_3 = (alpha, t^r u) with 1 <= r <= N-1, u unit,
      - D_1 = (D_{1,1}, D_{1,2}) with v(D_{1,2}) < min(N+r, r + v(D_{1,1})),
      - D_0 = lam * D_1 + (mu, 0) with lam integral, mu in t^N,
      - U_0 = (t^{c_0}, 0), U_1 = t^{c_1} (1, f_1) (f_1 in t R), v(v_0) >= 3N-1, v(v_1) >= 2N,
      - v(v_2) == 2N-1, v(v_3) <= 2N-1.
    Returns exact lift [X', B', P', w'] preserving all factors mod t^N and G identically.
    """
    orig = [X, B, P, w]
    E = rad(X, B, P, w, G)
    assert E[1] == (O, O, O) and E[2] == (O, O, O) and E[3] == (O, O, O)
    assert E[0][0] == O and E[0][1] == O and E[0][2].v() >= M
    e0 = E[0][2]
    if not e0.n:
        return orig

    H11, H21 = X[1][1], X[1][2]
    H12, H22 = X[2][1], X[2][2]
    assert H11.v() >= 2 * N - 1 and H12.v() >= 2 * N - 1
    assert H21.v() >= 3 * N - 1 and H22.v() >= 3 * N - 1

    b0, D01, D02 = B[0]
    b1, D11, D12 = B[1]
    b2, D21, D22 = B[2]
    b3, alpha, D32 = B[3]
    assert D21 == I and D22 == O and D32.v() == r_order and 1 <= r_order <= N - 1
    assert D12.v() < min(N + r_order, r_order + D11.v())
    lam = D02 / D12
    mu = D01 - lam * D11
    assert lam.v() >= 0 and mu.v() >= N

    p0, U01, U02 = P[0]
    p1, U11, U12 = P[1]
    p2, U21, U22 = P[2]
    p3, U31, U32 = P[3]
    assert U02 == O and U01.v() < N and U11.v() < N and U12.v() > U11.v()
    assert w[2].v() == 2 * N - 1 and w[3].v() <= 2 * N - 1

    b1_t = b1 - b2 * D11
    b3_t = b3 - b2 * alpha
    beta0 = b0 - lam * b1 - b2 * mu
    gamma3 = b3_t - b1_t * D32 / D12

    def finish_after_detight(Xn, Bn, Pn, wn):
        """After top-row de-tightening (X[0][0] = t^(N-1) + dX00, X[1][0] = P1, X[2][0] = P2,
        and lower rows unchanged with E_1=E_2=E_3=0, E_0=(0,0,e0), and both labels 2,3 slack
        along l_1: v(w'_2) <= 2N-2 and (v(alpha) >= 1 or v(w'_3) <= 2N-2)),
        apply F_ker at scale t^(2N-2) and close gap 0 cleanly."""
        # Build explicit F_ker generator z with Y_1 = (0, 1) (transverse to U_0 = (t^{c_0}, 0)!):
        # We need V(z) D_1 + U_1 x_1 = 0 on BOTH rows of Label 1!
        # Take Y_1 = (0, 1), choose Y_2 = (0, y22) so Label 1 transverse row vanishes:
        #   pi_1(t^N D11 (0, 1) + t^(N-r) D12 (0, y22)) = 0  ==>  t^(N-r) D12 y22 = -t^N D11
        #   ==> y22 = -t^r D11 / D12 (order r + v(D11) - v(D12) >= 1, so Y_2 in t R^2!).
        # Wait: Label 1 parallel row is U_11 x_1 + (0,0) = 0? Let's check exact coordinates!
        # U_1 = (U11, U12) with v(U11) < v(U12), so pi_1 = (-U12/U11, 1).
        # V(z) D_1 = (0, t^N D11 + t^(N-r) D12 y22) = (0, 0) IDENTICALLY when y22 = -t^r D11 / D12!!
        # Therefore x_1 = 0 IDENTICALLY, and V(z) D_1 = (0, 0) IDENTICALLY!
        # And on Label 0: V(z) D_0 = (0, t^N D01 + t^(N-r) D02 y22) = (0, t^N (D01 - lam D11)) = (0, t^N mu) in t^(2N) R!
        y22 = -t(r_order) * D11 / D12
        assert y22.v() >= 1
        # Scale by t^(2N-2): dH = [[0, 0], [t^(3N-2), t^(3N-2-r) * y22]]
        # Note: t^(3N-2-r) * y22 = -t^(3N-2) D11 / D12 has order (3N-2) + v(D11) - v(D12) >= (3N-2) - (r-1) >= 2N >= N!
        dH21 = t(3 * N - 2)
        dH22 = t(3 * N - 2 - r_order) * y22
        assert dH21.v() >= N and dH22.v() >= N
        # Apply dH to Xn (row 2 of cols 1,2):
        Xn2 = [
            Xn[0],
            (Xn[1][0], Xn[1][1], Xn[1][2] + dH21),
            (Xn[2][0], Xn[2][1], Xn[2][2] + dH22),
        ]
        # Check new H21' has order 3N-2 (since H21 in t^(3N-1))!
        H21p = Xn2[1][2]
        assert H21p.v() == 3 * N - 2
        # Active labels 2 and 3 absorb dH * D_k into U_{k,2}:
        # Label 2: dH * D_2 = (0, dH21) = (0, t^(3N-2)), divided by wn[2] (order <= 2N-2) -> in t^N!
        # Label 3: dH * D_3 = (0, t^(3N-2) * (alpha - D11 * D32 / D12)), order >= 3N-1 if v(alpha)>=1, else 3N-2 (and v(wn[3])<=2N-2)!
        Pn2 = list(Pn)
        for k in (2, 3):
            Dk1, Dk2 = Bn[k][1], Bn[k][2]
            sp2 = dH21 * Dk1 + dH22 * Dk2
            du2 = -sp2 / wn[k]
            assert du2.v() >= N
            Pn2[k] = (Pn[k][0], Pn[k][1], Pn[k][2] + du2)
        # Label 1: dH21 * D11 + dH22 * D12 == 0 identically!
        assert dH21 * D11 + dH22 * D12 == O
        # Label 0: residual in row 2 is e0 - (dH21 * D01 + dH22 * D02) = e0 - t^(3N-2) * mu (order >= 4N-2)!
        res0_2 = e0 - (dH21 * D01 + dH22 * D02)
        assert res0_2.v() >= 4 * N - 2
        step = res0_2 / H21p  # order >= (4N-2) - (3N-2) = N!
        assert step.v() >= N
        # Move D_{0,1} by step -> row 1 spill H11 * step absorbed by dv0 = -H11 * step / U01 (order >= 2N)!
        dv0 = -H11 * step / U01
        assert dv0.v() >= 2 * N
        wn2 = list(wn)
        wn2[0] = wn[0] + dv0
        Bn2 = list(Bn)
        Bn2[0] = (Bn[0][0], Bn[0][1] + step, Bn[0][2])
        # Recompute b_i on all 4 labels via Xn2[0][0] (order N-1):
        En_top = rad(Xn2, Bn2, Pn2, wn2, G)
        for i in range(4):
            assert En_top[i][1] == O and En_top[i][2] == O
            db_i = En_top[i][0] / Xn2[0][0]
            assert db_i.v() >= N
            Bn2[i] = (Bn2[i][0] + db_i, Bn2[i][1], Bn2[i][2])
        return [Xn2, Bn2, Pn2, wn2]

    # --- Part (A): Pure Row-2 Q_2-move (works for ALL U_2, even coincident, ALL alpha, ALL p_i!) ---
    if beta0.n:
        q2_v = e0.v() - beta0.v()
        h22_v = q2_v + b1_t.v() - D12.v()
        l3_v = q2_v + gamma3.v()
        if q2_v >= N and h22_v >= N and l3_v >= N + w[3].v():
            Q2 = e0 / beta0
            dH21 = -Q2 * b2
            dH22 = -Q2 * b1_t / D12
            Xn = [
                (X[0][0], X[0][1], X[0][2] + Q2),
                (X[1][0], X[1][1], X[1][2] + dH21),
                (X[2][0], X[2][1], X[2][2] + dH22),
            ]
            Pn = list(P)
            Pn[3] = (p3, U31, U32 - Q2 * gamma3 / w[3])
            stats["thm3_partA_pure_Q2"] += 1
            return [Xn, B, Pn, w]

    # Remaining parts assume tight active label 2 has invisible U_2 and unit p_2!
    if v((U21, U22)) < N or p2.v() != 0:
        return None

    rho1, rho2 = I, -D11 / D12
    assert rho2.v() >= -(r_order - 1) >= -(N - 2)

    # --- Part (B): v(alpha) >= 1 -> top-row P-de-tightening (all fields incl. F_2, all N >= 2!) ---
    if alpha.v() >= 1:
        P1 = -p2 * t(2 * N - 2) * rho1
        P2 = -p2 * t(2 * N - 2) * rho2
        assert P1.v() >= N and P2.v() >= N
        v2n = w[2] + t(2 * N - 2)
        assert v2n.v() == 2 * N - 2
        Xn = [X[0], (P1, H11, H21), (P2, H12, H22)]
        Pn = list(P)
        Pn[2] = (p2, U21 * w[2] / v2n, U22 * w[2] / v2n)
        wn = list(w)
        wn[2] = v2n
        # Absorb top-row spills on labels 0 and 3 into b_0, b_3 (already O(t^(2N-1))!):
        Bn = list(B)
        En = rad(Xn, Bn, Pn, wn, G)
        for i in (0, 1, 2, 3):
            db_i = En[i][0] / Xn[0][0]
            assert db_i.v() >= N
            Bn[i] = (Bn[i][0] + db_i, Bn[i][1], Bn[i][2])
        stats["thm3_partB_alpha_ge_1"] += 1
        return finish_after_detight(Xn, Bn, Pn, wn)

    # Now v(alpha) == 0 (unit alpha).
    # --- Part (C): Label 3 ALSO has invisible U_3 and unit p_3 ---
    if v((U31, U32)) >= N and p3.v() == 0:
        rho_D3 = alpha * rho1 + D32 * rho2
        assert rho_D3.v() == 0
        # Choose shift order L = 2N-2 (or 2N-3 over F_2 when v(w[3]) == 2N-2 and v(D12)-v(D11) <= N-3):
        picked = None
        for L_sh in (2 * N - 2, 2 * N - 3):
            if L_sh + D11.v() - D12.v() < N or L_sh < N or L_sh + N < 2 * N - 1:
                continue
            for c_xi in range(1, q):
                xi = t(L_sh, c_xi)
                v2n = w[2] + xi
                P1 = -p2 * xi * rho1
                P2 = -p2 * xi * rho2
                PD3 = P1 * alpha + P2 * D32
                v3n = w[3] - PD3 / p3
                if v2n.v() <= 2 * N - 2 and v3n.v() <= 2 * N - 2:
                    if (U31 * w[3] / v3n - U31).v() >= N and (U32 * w[3] / v3n - U32).v() >= N:
                        picked = (L_sh, P1, P2, v2n, v3n)
                        break
            if picked is not None:
                break
        if picked is not None:
            L_sh, P1, P2, v2n, v3n = picked
            Xn = [X[0], (P1, H11, H21), (P2, H12, H22)]
            Pn = list(P)
            Pn[2] = (p2, U21 * w[2] / v2n, U22 * w[2] / v2n)
            Pn[3] = (p3, U31 * w[3] / v3n, U32 * w[3] / v3n)
            wn = list(w)
            wn[2], wn[3] = v2n, v3n
            Bn = list(B)
            En = rad(Xn, Bn, Pn, wn, G)
            for i in range(4):
                db_i = En[i][0] / Xn[0][0]
                assert db_i.v() >= N
                Bn[i] = (Bn[i][0] + db_i, Bn[i][1], Bn[i][2])
            stats[f"thm3_partC_L={L_sh}"] += 1
            return finish_after_detight(Xn, Bn, Pn, wn)

    # --- Step 0 for Parts (D) & (E): if u_3 is completely invisible (in t^N R^3), lower v(w[3]) to <= N! ---
    Pn0 = list(P)
    wn0 = list(w)
    u3_invis = (p3.v() >= N and U31.v() >= N and U32.v() >= N)
    if u3_invis and wn0[3].v() > N:
        v3_low = wn0[3] + t(N)
        assert v3_low.v() == N
        Pn0[3] = (p3 * wn0[3] / v3_low, U31 * wn0[3] / v3_low, U32 * wn0[3] / v3_low)
        wn0[3] = v3_low
        # Re-check Part (A) with lowered v(wn0[3]) <= N!
        if beta0.n:
            q2_v = e0.v() - beta0.v()
            h22_v = q2_v + b1_t.v() - D12.v()
            l3_v = q2_v + gamma3.v()
            if q2_v >= N and h22_v >= N and l3_v >= N + wn0[3].v():
                Q2 = e0 / beta0
                dH21 = -Q2 * b2
                dH22 = -Q2 * b1_t / D12
                Xn = [
                    (X[0][0], X[0][1], X[0][2] + Q2),
                    (X[1][0], X[1][1], X[1][2] + dH21),
                    (X[2][0], X[2][1], X[2][2] + dH22),
                ]
                Pn0[3] = (Pn0[3][0], Pn0[3][1], Pn0[3][2] - Q2 * gamma3 / wn0[3])
                stats["thm3_partA_after_step0"] += 1
                return [Xn, B, Pn0, wn0]

    # --- Part (D): Coupled (Delta X_{1,1}, P)-de-tightening when v(w[3]) <= 2N-2 and v(gamma3) <= N-2 ---
    if wn0[3].v() <= 2 * N - 2 and gamma3.n:
        rho_D3 = alpha * rho1 + D32 * rho2
        dX11 = p2 * t(2 * N - 2) * rho_D3 / gamma3
        P1 = -p2 * t(2 * N - 2) - b2 * dX11
        P2 = (p2 * t(2 * N - 2) * D11 - dX11 * b1_t) / D12
        top0_spill = dX11 * beta0 - p2 * t(2 * N - 2) * mu
        if dX11.v() >= N and P1.v() >= N and P2.v() >= N and top0_spill.v() >= 2 * N - 1:
            v2n = wn0[2] + t(2 * N - 2)
            assert v2n.v() == 2 * N - 2
            Xn = [(X[0][0] + dX11, O, O), (P1, H11, H21), (P2, H12, H22)]
            Pn0[2] = (p2, U21 * wn0[2] / v2n, U22 * wn0[2] / v2n)
            wn0[2] = v2n
            Bn = list(B)
            En = rad(Xn, Bn, Pn0, wn0, G)
            assert En[1][0] == O and En[2][0] == O and En[3][0] == O
            db0 = En[0][0] / Xn[0][0]
            assert db0.v() >= N
            Bn[0] = (Bn[0][0] + db0, Bn[0][1], Bn[0][2])
            stats["thm3_partD_cramer_detight"] += 1
            return finish_after_detight(Xn, Bn, Pn0, wn0)

    # --- Part (E): Generalized Control-C 4-corner (P, Q_2, db_0, db_3, dD_{0,1}, dv_0, dv_2, dv_3) for N >= 4 ---
    if N >= 4 and u3_invis and gamma3.v() >= N - 1 and D12.v() <= b1_t.v() + N - 3:
        h_val = p0 * H11 / U01
        assert h_val.v() >= N
        # Four corners (use_P in {False, True}, use_D01 in {False, True}):
        # Guaranteed min valuation <= 2N + 1 by A_{1,1} - A_{1,0} - A_{0,1} + A_{0,0} = p_2 * t^(2N+1)!
        best = None
        for use_P in (False, True):
            for use_D01 in (False, True):
                dD01 = t(N) if use_D01 else O
                if use_P:
                    P1 = -p2 * t(2 * N) * rho1
                    P2 = -p2 * t(2 * N) * rho2
                    db0 = (p2 * t(2 * N) * (mu + dD01) + h_val * dD01) / t(N - 1)
                else:
                    P1, P2 = O, O
                    db0 = (h_val * dD01) / t(N - 1)
                beta0_p = beta0 + db0 - b2 * dD01
                if beta0_p.v() <= 2 * N + 1:
                    best = (use_P, use_D01, P1, P2, dD01, db0, beta0_p)
                    break
            if best is not None:
                break
        assert best is not None, "Four-corner identity guarantees v(beta0') <= 2N + 1!"
        use_P, use_D01, P1, P2, dD01, db0, beta0_p = best
        assert db0.v() >= N and P1.v() >= N and P2.v() >= N
        dv0 = -H11 * dD01 / U01
        assert dv0.v() >= 2 * N
        # Apply P, dv2, db3, dD01, db0, dv0:
        Bn = list(B)
        Pn = list(Pn0)
        wn = list(wn0)
        if use_P:
            v2n = wn[2] + t(2 * N)
            assert v2n.v() == 2 * N - 1
            Pn[2] = (p2, U21 * wn[2] / v2n, U22 * wn[2] / v2n)
            wn[2] = v2n
            PD3 = P1 * alpha + P2 * D32
            db3 = -PD3 / t(N - 1)
            assert db3.v() == N + 1
            Bn[3] = (Bn[3][0] + db3, Bn[3][1], Bn[3][2])
        else:
            db3 = O
        Bn[0] = (Bn[0][0] + db0, Bn[0][1] + dD01, Bn[0][2])
        wn[0] = wn[0] + dv0
        # Now apply Row-2 Q_2-move!
        e0_p = e0 - H21 * dD01
        assert e0_p.v() >= 4 * N - 2
        Q2 = e0_p / beta0_p
        dH21 = -Q2 * b2
        dH22 = -Q2 * b1_t / D12
        assert Q2.v() >= 2 * N - 3 >= N
        assert dH21.v() >= N and dH22.v() >= N
        Xn = [
            (X[0][0], O, Q2),
            (P1, H11, H21 + dH21),
            (P2, H12, H22 + dH22),
        ]
        # Label 3 row-2 spill = Q2 * (gamma3 + db3), order >= (2N-3) + (N-1) = 3N-4 >= 2N (since N >= 4)!
        sp3 = Q2 * (gamma3 + db3)
        du32 = -sp3 / wn[3]
        assert du32.v() >= N
        Pn[3] = (Pn[3][0], Pn[3][1], Pn[3][2] + du32)
        stats[f"thm3_partE_4corner_P={int(use_P)}_D={int(use_D01)}"] += 1
        return [Xn, Bn, Pn, wn]

    return None


def run_theorem3_tests():
    """Verify Theorem 3 (off-diagonal mixed (2,1,2,3) 4N-2 repairs) across F_2, F_3, F_4, F_5 for N = 4, 5,
    with arbitrary series, adversarial binary cancellations, and randomized stress tests."""
    o = (O, O, O)
    rng = random.Random(2026122902)

    for q0 in (2, 3, 4, 5):
        for N0 in (4, 5):
            set_params(q0, N0)

            def rp(k):
                return t(k, rng.randrange(q)) + t(k + 1, rng.randrange(q))

            # 1. Part (A): Pure Row-2 Q_2-move EVEN WITH COINCIDENT U_2 and unit b_0!
            X0 = [(t(a), O, O), (O, t(2 * N - 1), t(3 * N - 1)), (O, t(2 * N), t(3 * N))]
            B0 = [(I + t(1), t(1) + t(N), I), (t(1), t(1), I), (I, I, O), (t(2), I, t(1))]
            P0 = [(I, I, O), (O, I, t(1)), (I, I, O), (I, I, t(1))]
            w0 = [t(3 * N), t(2 * N), t(2 * N - 1), t(2 * N - 1)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, 1)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)

            # 2. Part (B): v(alpha) >= 1, invisible U_2, unit p_2, arbitrary b_i, arbitrary coincident U_3, p_3 = 0!
            for r0 in (1, N - 1):
                X0 = [(t(a), O, O), (O, t(2 * N - 1), t(3 * N - 1)), (O, t(2 * N - 1), t(3 * N - 1))]
                D11, D12 = I, t(r0 - 1)  # tightest possible pole v(D12) - v(D11) = r0 - 1!
                lam0, mu0 = I + t(1), t(N)
                B0 = [
                    (t(2 * N), lam0 * D11 + mu0, lam0 * D12),
                    (I, D11, D12),
                    (I + t(1), I, O),
                    (I, t(1), t(r0)),
                ]
                P0 = [(I, t(N - 1), O), (O, I, t(1)), (I, t(N), t(N)), (O, I, t(1))]
                w0 = [t(3 * N - 1), t(2 * N), t(2 * N - 1), t(2 * N - 1)]
                E0 = [(O, O, t(M)), o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, r0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)

            # 3. Part (C): v(alpha) == 0, invisible U_2, U_3, unit p_2, p_3, INCLUDING binary cancellation v(w_3) == 2N-2!
            for r0 in (1, N - 2):
                X0 = [(t(a), O, O), (O, t(2 * N - 1), t(3 * N - 1)), (O, t(2 * N), t(3 * N))]
                D11, D12 = I, t(r0 - 1)
                B0 = [(O, t(N), O), (O, D11, D12), (O, I, O), (O, I, t(r0))]
                P0 = [(I, I, O), (O, I, t(1)), (I, t(N), O), (I, O, t(N))]
                w0 = [O, O, t(2 * N - 1), t(2 * N - 2)]  # forces L = 2N - 3 over F_2!
                E0 = [(O, O, t(M)), o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, r0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)

            # 4. Part (D): v(alpha) == 0, invisible U_2, unit p_2, arbitrary p_3 = 0, visible U_3, v(gamma3) <= N-2!
            X0 = [(t(a), O, O), (O, t(2 * N - 1), t(3 * N - 1)), (O, t(2 * N), t(3 * N))]
            B0 = [(t(2 * N), t(N), O), (t(1), t(1), I), (t(1), I, O), (t(N - 2), I, t(1))]
            P0 = [(I, I, O), (O, I, t(1)), (I, t(N), O), (O, I, t(1))]
            w0 = [O, O, t(2 * N - 1), t(2 * N - 2)]
            E0 = [(O, O, t(M)), o, o, o]
            G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
            out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, 1)
            assert out is not None
            verify_lift([X0, B0, P0, w0], out, G0, M)

            # 5. Part (E): Generalized Control-C 4-corner adversarial cancellation cases!
            # adv=0: P=0, D=1 wins; adv=1: P=1, D=0 wins (h == b_2 t^(N-1));
            # adv=2: P=0, D=1 wins with mu = -t^N; adv=3: P=1, D=1 ONLY corner (beta0 = 0, h == b_2 t^(N-1), mu = 0)!
            for adv in range(4):
                r0 = 1 if adv < 2 else N - 1
                D11, D12 = t(1), I  # v(D12) = 0 <= v(b1_t) for ALL b1, b2!
                b2_adv = t(N) if adv in (1, 3) else I
                H11_adv = b2_adv * t(N - 1) if adv in (1, 3) else t(2 * N - 1)  # forces h == b_2 t^(N-1)!
                if adv == 2:
                    mu_adv = -t(N)  # forces 1 + mu/t^N == 0 mod t!
                elif adv == 3:
                    mu_adv = O      # forces A_{0,0}=A_{0,1}=A_{1,0}=0, so ONLY A_{1,1}=p_2 t^(2N+1) survives!
                else:
                    mu_adv = t(N)
                lam_adv = I if adv % 2 else O
                b1_adv = t(2) if adv % 2 else O
                b0_adv = lam_adv * b1_adv + b2_adv * mu_adv
                b1_t_adv = b1_adv - b2_adv * D11
                b3_adv = b2_adv + b1_t_adv * t(r0) + t(N - 1)  # gamma3 == t^(N-1)!
                X0 = [(t(a), O, O), (O, H11_adv, t(3 * N - 1)), (O, t(2 * N), t(3 * N))]
                B0 = [(b0_adv, lam_adv * D11 + mu_adv, lam_adv * D12), (b1_adv, D11, D12), (b2_adv, I, O), (b3_adv, I, t(r0))]
                P0 = [(I, I, O), (O, I, t(1)), (I, t(N), t(N)), (t(N), t(N), t(N))]
                w0 = [O, O, t(2 * N - 1), t(2 * N - 1)]  # tests Step 0 lowering w_3 from 2N-1 to N too!
                E0 = [(O, O, t(M)), o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, r0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)

            # 6. Randomized arbitrary-series stress test for Theorem 3(iii) (D12 unit, invisible U_2, unit p_2, invisible u_3)!
            for trial in range(25):
                r0 = rng.randrange(1, N)
                D11 = rp(rng.choice([0, 1, 2]))
                D12 = I + rp(1)
                lam0 = rp(rng.choice([0, 1, 2]))
                mu0 = rp(N)
                alpha0 = I + rp(1) if rng.randrange(2) else rp(1)
                u_r = I + rp(1)
                b1_r = rp(rng.choice([0, 1, N - 1, N]))
                b2_r = rp(rng.choice([0, 1, N - 1, N]))
                b3_r = rp(rng.choice([0, 1, N - 1, N]))
                b0_r = rp(rng.choice([0, 1, N - 1, 2 * N + 2]))
                X0 = [
                    (t(a), O, O),
                    (O, rp(2 * N - 1), rp(3 * N - 1)),
                    (O, rp(2 * N - 1), rp(3 * N - 1)),
                ]
                B0 = [
                    (b0_r, lam0 * D11 + mu0, lam0 * D12),
                    (b1_r, D11, D12),
                    (b2_r, I, O),
                    (b3_r, alpha0, t(r0) * u_r),
                ]
                c0 = rng.randrange(0, N)
                c1 = rng.randrange(0, N)
                P0 = [
                    (rp(rng.choice([0, 1, N])), t(c0), O),
                    (rp(rng.choice([0, 1, N])), t(c1), t(c1 + 1) * (I + rp(1))),
                    (I + rp(1), rp(N), rp(N)),
                    (rp(N), rp(N), rp(N)),
                ]
                w0 = [
                    rp(3 * N - 1),
                    rp(2 * N),
                    t(2 * N - 1) + rp(2 * N),
                    t(rng.choice([N, 2 * N - 2, 2 * N - 1])) + rp(2 * N),
                ]
                E0 = [(O, O, t(M, rng.randrange(1, q)) + rp(M + 1)), o, o, o]
                G0 = [va(y, er) for y, er in zip(mulprod(X0, B0, P0, w0), E0)]
                out = solve_mixed_2123_offdiag(X0, B0, P0, w0, G0, r0)
                assert out is not None
                verify_lift([X0, B0, P0, w0], out, G0, M)
                stats["thm3_rand_arbitrary_series"] += 1
    print("Theorem 3 (mixed (2,1,2,3) off-diagonal repairs) ALL PASSED across F_2, F_3, F_4, F_5 and N = 4, 5!")


if __name__ == "__main__":
    assert __debug__
    run_theorem1_tests()
    run_theorem2_tests()
    run_theorem3_tests()
    run_controls()
    print("\nSummary counts:")
    for k0 in sorted(stats):
        print(f"  {k0}: {stats[k0]}")
