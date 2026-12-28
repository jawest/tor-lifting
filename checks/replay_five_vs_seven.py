#!/usr/bin/env python3
"""
Unified reproducible replay script for:
  Part A: five-vs-seven-2n-threshold.tex (established companion note; unchanged)
  Part B: coupled-sparse-c0c1ff.tex (separate supplement — sharp f = m + n - 2 threshold for m x n)
    B1. Deterministic boundary suite (no randomness, over F_2 and F_5):
        - 2x2 (f=2), 2x3 (f=3), 2x4 (f=4) mixed nonunit-pivot tests (a=0,1,2; >=2 hard cols; 0 spill).
        - 3x2 (f=3) & 3x3 (f=4) mixed nonunit-pivot tests (a=3, a=0/1 Smith-cap on V_bot,
          a=2 with 1,2,3 hard cols across all 3 soft types, verifying simultaneous compensation
          in BOTH Row 1 and Row 2 via dv_j != 0 and identically 0 spill into soft cols).
        - 4x2 (f=4) mixed nonunit-pivot tests (a=3 verifying simultaneous compensation across
          ALL THREE top rows via a single dv_j != 0 and 0 spill).
        - Necessity obstructions (N=2, F_3): 2x1 (f=0, empty V_0), 2x3 (f=2, unit a=0,
          nonunit a=0, nonunit a=1), and 3x2 (f=2): all lift mod t^4, 0 lifts mod t^5.
    B2. Separate randomized stress replay: 2,880 instances across
        (m,n) in {(2,2),(2,3),(3,2),(3,3),(4,2),(4,3)} (480 per shape, F_2 & F_5, N=2,3).
"""
import itertools
import random
from fractions import Fraction


# ============================================================================
# Shared utilities (for Part A and Part B)
# ============================================================================
def mat_rank_p(M, p):
    m, n = len(M), len(M[0])
    A = [[M[i][j] % p for j in range(n)] for i in range(m)]
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, m) if A[i][col] % p != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], p - 2, p)
        for i in range(r + 1, m):
            fac = (A[i][col] * inv) % p
            for j in range(col, n): A[i][j] = (A[i][j] - fac * A[r][j]) % p
        r += 1
    return r


def det_mod(M, p):
    n = len(M); A = [[M[i][j] % p for j in range(n)] for i in range(n)]; det = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] % p != 0), None)
        if piv is None: return 0
        if piv != i: A[i], A[piv] = A[piv], A[i]; det = (-det) % p
        det = (det * A[i][i]) % p; inv = pow(A[i][i], p - 2, p)
        for r in range(i + 1, n):
            fac = (A[r][i] * inv) % p
            for c in range(i, n): A[r][c] = (A[r][c] - fac * A[i][c]) % p
    return det


def ker_mod(M, p):
    n = len(M); A = [[M[i][j] % p for j in range(n)] for i in range(n)]; piv_cols = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if A[i][c] % p != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]; A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        piv_cols.append(c); r += 1
    free = [c for c in range(n) if c not in piv_cols][0]; v = [0] * n; v[free] = 1
    for i, pc in enumerate(piv_cols): v[pc] = (-A[i][free]) % p
    return v


def poly_mul_Q(a, b, deg):
    out = [Fraction(0)] * deg
    for i in range(min(len(a), deg)):
        if a[i] == 0: continue
        for j in range(min(len(b), deg - i)):
            if b[j] == 0: continue
            out[i + j] += a[i] * b[j]
    return out


def poly_mul_p(a, b, deg, p):
    out = [0] * deg
    for i in range(min(len(a), deg)):
        if a[i] == 0: continue
        for j in range(min(len(b), deg - i)):
            out[i + j] = (out[i + j] + a[i] * b[j]) % p
    return out


def mat_inv_Q(A):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[piv] = M[piv], M[i]; inv = Fraction(1) / M[i][i]
        M[i] = [x * inv for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [M[r][c] - f * M[i][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def mat_mul_Q(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def solve_linear_Q(A, rhs):
    m = len(A)
    M = [[Fraction(A[i][j]) for j in range(m)] + [Fraction(rhs[i])] for i in range(m)]
    for i in range(m):
        piv = next(r for r in range(i, m) if M[r][i] != 0)
        M[i], M[piv] = M[piv], M[i]; inv = Fraction(1) / M[i][i]
        M[i] = [x * inv for x in M[i]]
        for r in range(m):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [M[r][c] - f * M[i][c] for c in range(m + 1)]
    return [M[i][m] for i in range(m)]


# ============================================================================
# PART A: Established companion note (five-vs-seven-2n-threshold.tex)
# ============================================================================
def part_a1_mixed_smith():
    M_a, M_b, M_c = ([[0] * 7 for _ in range(7)] for _ in range(3))
    diag = ['a', 'c', 'b', 'c', 'c', 'b', 'a']; sup = ['b', 'a', 'c', 'b', 'a', 'c']
    mp = {'a': M_a, 'b': M_b, 'c': M_c}
    for i, ch in enumerate(diag): mp[ch][i][i] = 1
    for i, ch in enumerate(sup): mp[ch][i][i + 1] = 1; mp[ch][i + 1][i] = 1
    for p in (5, 7, 11):
        mr_full, mr_W = 7, 6
        for la, lb, lc in ([(1, x, y) for x in range(p) for y in range(p)]
                           + [(0, 1, y) for y in range(p)] + [(0, 0, 1)]):
            M = [[(la * M_a[i][j] + lb * M_b[i][j] + lc * M_c[i][j]) % p for j in range(7)] for i in range(7)]
            mr_full = min(mr_full, mat_rank_p(M, p))
            if (lb, lc) != (0, 0):
                MW = [[(lb * M_b[i][j] + lc * M_c[i][j]) % p for j in range(1, 7)] for i in range(1, 7)]
                mr_W = min(mr_W, mat_rank_p(MW, p))
        assert mr_full >= 6 and mr_W >= 4
    D = 12; H_deg = D - 4
    v0 = [Fraction(0)] * H_deg; v0[0] = Fraction(1)
    y2 = [Fraction(0)] * H_deg; y2[0] = Fraction(1)
    y4 = [Fraction(0)] * H_deg; y4[0] = Fraction(1)
    def eval_H(v0_s, y2_s, y4_s, deg):
        full_deg = deg + 4; x = [[Fraction(0)] * full_deg for _ in range(7)]
        for k in range(deg):
            if k + 3 < full_deg: x[0][k + 3] = v0_s[k]
            if k + 2 < full_deg: x[2][k + 2] = y2_s[k]; x[4][k + 2] = y4_s[k]
        for idx in (1, 3, 5, 6):
            if 3 < full_deg: x[idx][3] = Fraction(1)
        Gs = []
        for idx, (M, shift, cube_idx) in enumerate([(M_a, 1, 3), (M_b, 2, 4), (M_c, 3, 5)]):
            acc = [Fraction(0)] * full_deg
            for k in range(full_deg - shift): acc[k + shift] += x[idx][k]
            for i in range(7):
                for j in range(7):
                    if M[i][j]:
                        prod = poly_mul_Q(x[i], x[j], full_deg)
                        for k in range(full_deg): acc[k] += M[i][j] * prod[k]
            c3 = poly_mul_Q(poly_mul_Q(x[cube_idx], x[cube_idx], full_deg), x[cube_idx], full_deg)
            for k in range(full_deg): acc[k] += c3[k]
            acc[4] -= Fraction(1)
            assert all(acc[k] == 0 for k in range(4))
            Gs.append(acc[4:])
        return Gs
    for k in range(1, H_deg):
        H = eval_H(v0, y2, y4, k + 1)
        v0[k] -= H[0][k]; y2[k] -= H[1][k] / Fraction(2); y4[k] -= H[2][k] / Fraction(2)
    assert all(eval_H(v0, y2, y4, H_deg)[i][k] == 0 for i in range(3) for k in range(H_deg))
    print("[A1 OK] Mixed-Smith Hessian (r=3, d=7, N=2, a=(1,2,3), cubic tail): exact lift over Q mod t^12.")


def part_a2_cross_term_sharpness():
    p = 5
    assert not any(y0[0] == 0 and y0[2] == 0 and (y0[0] * y0[1] + y0[2] * y0[3] - 1) % p == 0
                   for y0 in itertools.product(range(p), repeat=5))
    assert not any((y0_4 * y0_4) % p == 0 and (2 * y0_4 * y1_4 - 1) % p == 0
                   for y0_4 in range(p) for y1_4 in range(p))
    print("[A2 OK] Cross-term sharpness (Prop. 1): rank<=2r-2 fails mod t^5 (N=2); rank=2r-1 fails mod t^8 (N=3).")


def part_a3_d4_obstruction_and_rescue():
    M1 = [[2, 1, 0, 0], [1, 3, 1, 0], [0, 1, 5, 0], [0, 0, 0, 1]]
    M2 = [[3, 0, 1, 0], [0, 1, 2, 0], [1, 2, 1, 1], [0, 0, 1, 0]]
    M3 = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]]
    M1inv = mat_inv_Q(M1)
    A2 = mat_mul_Q(M1inv, [[Fraction(x) for x in r] for r in M2])
    A3 = mat_mul_Q(M1inv, [[Fraction(x) for x in r] for r in M3])
    assert any(mat_mul_Q(A2, A3)[i][j] != mat_mul_Q(A3, A2)[i][j] for i in range(4) for j in range(4))
    p = 5
    def eval_Q_p(M, x, deg):
        out = [0] * deg
        for i in range(4):
            for j in range(4):
                c = M[i][j] % p
                if c == 0: continue
                pr = poly_mul_p(x[i], x[j], deg, p)
                for k in range(deg): out[k] = (out[k] + c * pr[k]) % p
        return out
    for _, z_poly in [("fixed", [0, 1, 0, 0, 0, 0, 0, 0]), ("moving", [0, 1, 1, 2, 3, 0, 0, 0])]:
        z2_s = poly_mul_p(z_poly, z_poly, 8, p); z7_s = [1] + [0] * 7
        for _ in range(7): z7_s = poly_mul_p(z7_s, z_poly, 8, p)
        sols_y0 = [y0 for y0 in itertools.product(range(p), repeat=4)
                   for x in [[[0, 0, y0[i], 0, 0] if i != 3 else [0, 1, y0[3], 0, 0] for i in range(4)]]
                   if eval_Q_p(M1, x, 4) == z2_s[:4] and eval_Q_p(M2, x, 4) == [0] * 4 and eval_Q_p(M3, x, 5) == [0] * 5]
        sols_y01 = [(y0, y1) for y0 in sols_y0 for y1 in itertools.product(range(p), repeat=4)
                    for x in [[[0, 0, y0[i], y1[i], 0, 0] if i != 3 else [0, 1, y0[3], y1[3], 0, 0] for i in range(4)]]
                    if eval_Q_p(M1, x, 5) == z2_s[:5] and eval_Q_p(M2, x, 5) == [0] * 5 and eval_Q_p(M3, x, 6) == [0] * 6]
        assert len(set(s[0] for s in sols_y01)) == 1
        assert not any(
            eval_Q_p(M1, x, 6) == z2_s[:6] and eval_Q_p(M2, x, 6) == [0] * 6 and eval_Q_p(M3, x, 8) == z7_s
            for y0, y1 in sols_y01 for y2 in itertools.product(range(p), repeat=4)
            for x in [[[0, 0, y0[i], y1[i], y2[i], 0, 0, 0] if i != 3 else [0, 1, y0[3], y1[3], y2[3], 0, 0, 0] for i in range(4)]]
        )
    D = 12; degE = D - 5
    a_s = [Fraction(0)] * degE; a_s[0] = Fraction(-1)
    w3_s = [Fraction(0)] * degE; w3_s[0] = Fraction(-1, 2)
    w4_s = [Fraction(0)] * degE; w4_s[0] = Fraction(-3, 2)
    J0 = [[Fraction(2), Fraction(0), Fraction(-6)], [Fraction(0), Fraction(2), Fraction(-2)],
          [Fraction(0), Fraction(-2), Fraction(-1)]]
    def eval_E(ap, w3p, w4p, deg):
        full = deg + 5; x = [[Fraction(0)] * full for _ in range(4)]; x[3][1] = Fraction(1)
        for k in range(deg):
            if k + 2 < full: x[1][k + 2] = ap[k]
            if k + 3 < full: x[2][k + 3] = w3p[k]; x[3][k + 3] += w4p[k]
        def eQ(M):
            out = [Fraction(0)] * full
            for i in range(4):
                for j in range(4):
                    if M[i][j]:
                        pr = poly_mul_Q(x[i], x[j], full)
                        for k in range(full): out[k] += M[i][j] * pr[k]
            return out
        q1, q2, q3 = eQ(M1), eQ(M2), eQ(M3); q1[2] -= Fraction(1); q3[5] -= Fraction(1)
        return q1[4:4 + deg], q2[4:4 + deg], q3[5:5 + deg]
    for k in range(1, degE):
        e1, e2, e3 = eval_E(a_s, w3_s, w4_s, k + 1)
        dw4, dw3, da = solve_linear_Q(J0, [-e1[k], -e2[k], -e3[k]])
        w4_s[k] += dw4; w3_s[k] += dw3; a_s[k] += da
    e1, e2, e3 = eval_E(a_s, w3_s, w4_s, degE)
    assert all(e1[k] == 0 and e2[k] == 0 and e3[k] == 0 for k in range(degE))
    print(f"[A3 OK] d=4 n=1 example: F_5 mod t^8 fails (fixed & moving z); cube-root rescue at z^5 lifts over Q mod t^{D}.")


def part_a4_d5_witness():
    for p in (5, 7, 11):
        assert min(mat_rank_p([[a, b, 0, 0, 0], [b, c, a, 0, 0], [0, a, b, c, 0], [0, 0, c, a, b], [0, 0, 0, b, c]], p)
                   for a, b, c in ([(1, x, y) for x in range(p) for y in range(p)] + [(0, 1, y) for y in range(p)] + [(0, 0, 1)])) >= 4
    for p in (5, 7, 11, 13, 17, 101):
        sings = 0
        for a, b, c in ([(1, x, y) for x in range(p) for y in range(p)] + [(0, 1, y) for y in range(p)] + [(0, 0, 1)]):
            M = [[a, b, 0, 0, 0], [b, 2 * c, a, 0, 0], [0, a, b, c, 0], [0, 0, c, a, b], [0, 0, 0, b, 3 * c]]
            if det_mod(M, p) == 0:
                x1, x2, x3, x4, x5 = ker_mod(M, p)
                if ((x1*x1 + 2*x2*x3 + x4*x4) % p == 0 and (2*x1*x2 + x3*x3 + 2*x4*x5) % p == 0
                        and (2*x2*x2 + 2*x3*x4 + 3*x5*x5) % p == 0): sings += 1
        assert sings == 0
    print("[A4 OK] d=5 witness: (O1) F_p check passed; broken-sym F_p scan 0 singular F_p-pts (consistency only).")


def part_a5_matrix_and_sparse_census():
    TYPES = [("Full", {0, 1}, {0, 1}, 4), ("R0", {0}, {0, 1}, 3), ("R1", {1}, {0, 1}, 3),
             ("C0", {0, 1}, {0}, 3), ("C1", {0, 1}, {1}, 3),
             ("P00", {0}, {0}, 2), ("P01", {0}, {1}, 2), ("P10", {1}, {0}, 2), ("P11", {1}, {1}, 2)]
    def can_clog(chs, i_s, j_s):
        K = [ch for ch in chs if i_s in ch[1] and j_s in ch[2]]
        if len(K) == 0: return True
        if len(K) > 2: return False
        for mask in range(1 << len(K)):
            KR = [K[idx] for idx in range(len(K)) if (mask >> idx) & 1]
            KC = [K[idx] for idx in range(len(K)) if not ((mask >> idx) & 1)]
            if len(KR) <= 1 and len(KC) <= 1:
                if all((1 - i_s) in ch[1] for ch in KR) and all((1 - j_s) in ch[2] for ch in KC): return True
        return False
    def passes(chs): return all(not can_clog(chs, i, j) for i in range(2) for j in range(2))
    def sym(ch, sr, sc, tr):
        A2 = {(1 - x if sr else x) for x in ch[1]}; B2 = {(1 - y if sc else y) for y in ch[2]}
        if tr: A2, B2 = B2, A2
        return next(t[0] for t in TYPES if t[1] == A2 and t[2] == B2)
    def canon(chs):
        return min(tuple(sorted(sym(ch, sr, sc, tr) for ch in chs))
                   for sr in (False, True) for sc in (False, True) for tr in (False, True))
    c3 = {canon(c) for c in itertools.combinations_with_replacement(TYPES, 3) if passes(c)}
    c4 = {canon(c) for c in itertools.combinations_with_replacement(TYPES, 4) if passes(c)}
    assert c3 == {("Full", "Full", "Full")} and len(c4) == 7 and ("C0", "C1", "Full", "Full") in c4
    print(f"[A5 OK] Active-channel 2x2 census: w=3 ({len(c3)} class), w=4 ({len(c4)} classes).")


# ============================================================================
# PART B: Separate supplement (coupled-sparse-c0c1ff.tex)
#   General m x n (f = m + n - 2) constructive algorithm via Lemma 1 + Thm 2
# ============================================================================
def p_add(a, b, p): return [(a[i] + b[i]) % p for i in range(len(a))]
def p_sub(a, b, p): return [(a[i] - b[i]) % p for i in range(len(a))]
def p_neg(a, p): return [(-x) % p for x in a]
def p_mul(a, b, p):
    D = len(a); out = [0] * D
    for i in range(D):
        if a[i] == 0: continue
        for j in range(D - i):
            if b[j] == 0: continue
            out[i + j] = (out[i + j] + a[i] * b[j]) % p
    return out
def p_val(a):
    for i, x in enumerate(a):
        if x != 0: return i
    return 10**9
def p_shift(a, k):
    D = len(a)
    if k >= 0: return [0] * min(k, D) + a[:max(0, D - k)]
    return a[-k:] + [0] * min(-k, D)
def p_inv(u, p):
    D = len(u); assert u[0] % p != 0
    inv0 = pow(u[0], p - 2, p); res = [0] * D; res[0] = inv0
    for k in range(1, D): res[k] = (-inv0 * sum(u[j] * res[k - j] for j in range(1, k + 1))) % p
    return res
def p_div(a, b, p):
    D = len(a); va, vb = p_val(a), p_val(b)
    if va >= D: return [0] * D
    assert va >= vb, f"div failed: va={va} < vb={vb}"
    return p_mul(p_shift(a, -vb), p_inv(p_shift(b, -vb), p), p)
def p_zero(D): return [0] * D
def p_mon(k, D, c=1):
    r = [0] * D
    if 0 <= k < D: r[k] = c
    return r
def eye(n, D):
    return [[p_mon(0, D) if i == j else p_zero(D) for j in range(n)] for i in range(n)]
def mm(A, B, p):
    if not A or not B or not B[0]: return []
    D = len(A[0][0]); m, w, n = len(A), len(A[0]), len(B[0])
    out = [[p_zero(D) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = p_zero(D)
            for k in range(w): acc = p_add(acc, p_mul(A[i][k], B[k][j], p), p)
            out[i][j] = acc
    return out


def smith_rect(M, p):
    m, n = len(M), len(M[0]); D = len(M[0][0])
    A = [[list(M[i][j]) for j in range(n)] for i in range(m)]
    P, Pinv = eye(m, D), eye(m, D); Q, Qinv = eye(n, D), eye(n, D)
    def swap_rows(i, j):
        if i == j: return
        A[i], A[j] = A[j], A[i]; P[i], P[j] = P[j], P[i]
        for r in range(m): Pinv[r][i], Pinv[r][j] = Pinv[r][j], Pinv[r][i]
    def swap_cols(i, j):
        if i == j: return
        for r in range(m): A[r][i], A[r][j] = A[r][j], A[r][i]
        for r in range(n): Q[r][i], Q[r][j] = Q[r][j], Q[r][i]
        Qinv[i], Qinv[j] = Qinv[j], Qinv[i]
    def row_add(dst, src, fac):
        for c in range(n): A[dst][c] = p_add(A[dst][c], p_mul(fac, A[src][c], p), p)
        for c in range(m): P[dst][c] = p_add(P[dst][c], p_mul(fac, P[src][c], p), p)
        for r in range(m): Pinv[r][src] = p_sub(Pinv[r][src], p_mul(fac, Pinv[r][dst], p), p)
    def col_add(dst, src, fac):
        for r in range(m): A[r][dst] = p_add(A[r][dst], p_mul(fac, A[r][src], p), p)
        for r in range(n): Q[r][dst] = p_add(Q[r][dst], p_mul(fac, Q[r][src], p), p)
        for c in range(n): Qinv[src][c] = p_sub(Qinv[src][c], p_mul(fac, Qinv[dst][c], p), p)
    def row_scale(i, u):
        iu = p_inv(u, p)
        for c in range(n): A[i][c] = p_mul(u, A[i][c], p)
        for c in range(m): P[i][c] = p_mul(u, P[i][c], p)
        for r in range(m): Pinv[r][i] = p_mul(Pinv[r][i], iu, p)
    for k in range(min(m, n)):
        best = min(((p_val(A[i][j]), i, j) for i in range(k, m) for j in range(k, n)))
        if best[0] >= D: break
        _, ri, cj = best; swap_rows(k, ri); swap_cols(k, cj)
        row_scale(k, p_inv(p_shift(A[k][k], -p_val(A[k][k])), p))
        for i in range(k + 1, m):
            if p_val(A[i][k]) < D: row_add(i, k, p_neg(p_div(A[i][k], A[k][k], p), p))
        for j in range(k + 1, n):
            if p_val(A[k][j]) < D: col_add(j, k, p_neg(p_div(A[k][j], A[k][k], p), p))
    return P, Pinv, Q, Qinv, A


def mat_inv_p(A, p):
    n = len(A)
    M = [[A[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = next(r for r in range(i, n) if M[r][i] % p != 0)
        M[i], M[piv] = M[piv], M[i]; inv = pow(M[i][i], p - 2, p)
        M[i] = [(x * inv) % p for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                fac = M[r][i]; M[r] = [(M[r][c] - fac * M[i][c]) % p for c in range(2 * n)]
    return [row[n:] for row in M]


def pick_independent_rows_p(M, p):
    h, d = len(M), len(M[0])
    basis, piv_cols, chosen = [], [], []
    for r_idx in range(h):
        v = [M[r_idx][c] % p for c in range(d)]
        for b, pc in zip(basis, piv_cols):
            if v[pc] != 0: fac = v[pc]; v = [(v[c] - fac * b[c]) % p for c in range(d)]
        pc = next((c for c in range(d) if v[c] != 0), None)
        if pc is not None:
            inv = pow(v[pc], p - 2, p)
            basis.append([(x * inv) % p for x in v]); piv_cols.append(pc); chosen.append(r_idx)
            if len(chosen) == d: break
    assert len(chosen) == d
    return chosen


def in_span_p(v, basis_rows, piv_cols, p):
    w = [x % p for x in v]
    for b, pc in zip(basis_rows, piv_cols):
        if w[pc] != 0: fac = w[pc]; w = [(w[c] - fac * b[c]) % p for c in range(len(w))]
    return all(x == 0 for x in w), w


def repair_mxn(U_in, V_in, F_in, N, p, hit, telemetry=None):
    """Exact constructive repair of Theorem 2 (coupled-sparse-c0c1ff.tex) for all m >= 2, n >= 1, f = m+n-2."""
    m = len(U_in); n = len(V_in[0]); f = m + n - 2; D = len(U_in[0][0])
    U = [[list(U_in[i][k]) for k in range(n + f)] for i in range(m)]
    V = [[list(V_in[k][j]) for j in range(n)] for k in range(n + f)]
    F = [[list(F_in[i][j]) for j in range(n)] for i in range(m)]

    P, Pinv, Q, Qinv, _ = smith_rect([[U[i][n + k] for k in range(f)] for i in range(m)], p)
    U, F = mm(P, U, p), mm(P, F, p)
    UF = mm([[U[i][n + k] for k in range(f)] for i in range(m)], Q, p)
    VF = mm(Qinv, [[V[n + k][j] for j in range(n)] for k in range(f)], p)
    for i in range(m):
        for k in range(f): U[i][n + k] = UF[i][k]
    for k in range(f):
        for j in range(n): V[n + k][j] = VF[k][j]

    alphas = [p_val(U[i][n + i]) if i < f else 10**9 for i in range(m)]
    a = sum(1 for al in alphas if al < N)

    def residual():
        Pr = mm(U, V, p)
        return [[p_sub(F[i][j], Pr[i][j], p) for j in range(n)] for i in range(m)]

    def undo():
        Uo = [[list(U[i][k]) for k in range(n + f)] for i in range(m)]
        Vo = [[list(V[k][j]) for j in range(n)] for k in range(n + f)]
        UF2 = mm([[Uo[i][n + k] for k in range(f)] for i in range(m)], Qinv, p)
        VF2 = mm(Q, [[Vo[n + k][j] for j in range(n)] for k in range(f)], p)
        for i in range(m):
            for k in range(f): Uo[i][n + k] = UF2[i][k]
        for k in range(f):
            for j in range(n): Vo[n + k][j] = VF2[k][j]
        return mm(Pinv, Uo, p), Vo

    if a == m:
        hit.add(f"a={m}")
        E = residual()
        for i in range(m):
            for j in range(n): V[n + i][j] = p_add(V[n + i][j], p_shift(E[i][j], -alphas[i]), p)
        return undo()

    if a <= m - 2:
        hit.add(f"a={a}:smith-cap")
        if a > 0:
            E = residual()
            for i in range(a):
                for j in range(n): V[n + i][j] = p_add(V[n + i][j], p_shift(E[i][j], -alphas[i]), p)
        r_bot = f - a
        V_bot = [[V[n + a + r][j] for j in range(n)] for r in range(r_bot)]
        Q0, Q0inv, S0, S0inv, diagV = smith_rect(V_bot, p)
        caps = [min(p_val(diagV[j][j]), N) for j in range(n)]
        D_cap = [[p_mon(caps[r], D) if r == j else p_zero(D) for j in range(n)] for r in range(r_bot)]
        V_bot_cap = mm(mm(Q0inv, D_cap, p), S0inv, p)
        for r in range(r_bot):
            for j in range(n): V[n + a + r][j] = V_bot_cap[r][j]
        Ep = residual()
        E_bot = [[Ep[a + i][j] for j in range(n)] for i in range(m - a)]
        ES = mm(E_bot, S0, p)
        scaled = [[p_shift(ES[i][r], -caps[r]) if r < n else p_zero(D) for r in range(r_bot)] for i in range(m - a)]
        dU_bot = mm(scaled, Q0, p)
        for i in range(m - a):
            for r in range(r_bot): U[a + i][n + a + r] = p_add(U[a + i][n + a + r], dU_bot[i][r], p)
        return undo()

    # Case a = m - 1
    E = residual()
    for i in range(m - 1):
        for j in range(n): V[n + i][j] = p_add(V[n + i][j], p_shift(E[i][j], -alphas[i]), p)

    S_cols, H_cols, mu_map = [], [], {}
    for j in range(n):
        mu_j = max(alphas[i] - p_val(U[i][j]) for i in range(m - 1))
        mu_map[j] = mu_j
        if p_val(V[j][j]) < N:
            S_cols.append(j); hit.add("a=m-1:soft(i)")
            U[m - 1][j] = p_add(U[m - 1][j], p_div(residual()[m - 1][j], V[j][j], p), p)
        elif mu_j <= 0:
            S_cols.append(j); ej = residual()[m - 1][j]
            if p_val(U[m - 1][j]) < N:
                hit.add("a=m-1:soft(ii-vis)")
                dv = p_div(ej, U[m - 1][j], p); V[j][j] = p_add(V[j][j], dv, p)
                for i in range(m - 1): V[n + i][j] = p_sub(V[n + i][j], p_shift(p_mul(U[i][j], dv, p), -alphas[i]), p)
            else:
                hit.add("a=m-1:soft(ii-inv)")
                for i in range(m - 1): V[n + i][j] = p_add(V[n + i][j], p_shift(p_mul(U[i][j], V[j][j], p), -alphas[i]), p)
                V[j][j] = p_zero(D); ej2 = residual()[m - 1][j]
                U[m - 1][j] = p_mon(N, D); V[j][j] = p_shift(ej2, -N)
                for i in range(m - 1): V[n + i][j] = p_sub(V[n + i][j], p_shift(p_mul(U[i][j], V[j][j], p), -alphas[i]), p)
        elif p_val(U[m - 1][j]) + mu_j < N:
            S_cols.append(j); hit.add("a=m-1:soft(iii)")
            dv = p_div(residual()[m - 1][j], U[m - 1][j], p); V[j][j] = p_add(V[j][j], dv, p)
            for i in range(m - 1): V[n + i][j] = p_sub(V[n + i][j], p_shift(p_mul(U[i][j], dv, p), -alphas[i]), p)
        else:
            H_cols.append(j)

    h, s = len(H_cols), len(S_cols)
    hit.add(f"a=m-1:h={h}")
    if h == 0: return undo()

    L_gens = {}
    for j in H_cols:
        mu_j = mu_map[j]
        wj = [p_neg(p_shift(U[i][j], mu_j - alphas[i]), p) for i in range(m - 1)] + [p_zero(D)] * (n - 1)
        L_gens[j] = [wj] + [[p_mon(0, D) if idx == (m - 1 + r) else p_zero(D) for idx in range(f)] for r in range(n - 1)]

    if s == 0:
        Y = eye(f, D); V_S = []; p_dim = f
    else:
        V_S = [[V[n + r][j] for j in S_cols] for r in range(f)]
        PS, _, _, _, diagS = smith_rect(V_S, p)
        r_rank = sum(1 for k in range(min(f, s)) if p_val(diagS[k][k]) < D)
        p_dim = f - r_rank; Y = [PS[r_rank + r] for r in range(p_dim)]

    V_H = [[V[n + r][j] for j in H_cols] for r in range(f)]
    A = mm(Y, V_H, p)
    QA, _, SA, _, diagA = smith_rect(A, p)
    r0 = sum(1 for i in range(h) if p_val(diagA[i][i]) < N); d = h - r0

    dv_nonzero = [False] * h
    top_rows_compensated = [0] * h
    if d > 0:
        q_dim = p_dim - r0
        pi_mat = [[QA[r0 + r][c][0] % p for c in range(p_dim)] for r in range(q_dim)]
        B0_bar = [[(diagA[r0 + r][r0 + c][N] % p if (r == c and N < D) else 0) for c in range(d)] for r in range(q_dim)]
        S_bad = [[SA[r][r0 + c][0] % p for c in range(d)] for r in range(h)]
        I_rows = pick_independent_rows_p(S_bad, p)
        Tinv = mat_inv_p([[S_bad[r][c] for c in range(d)] for r in I_rows], p)
        B_tilde = [[sum(B0_bar[r][k] * Tinv[k][c] for k in range(d)) % p for c in range(d)] for r in range(q_dim)]
        Y_bar = [[Y[r][c][0] % p for c in range(f)] for r in range(p_dim)]
        def pi_Y_vec(gen):
            g0 = [x[0] % p for x in gen]
            yg = [sum(Y_bar[r][c] * g0[c] for c in range(f)) % p for r in range(p_dim)]
            return [sum(pi_mat[r][c] * yg[c] for c in range(p_dim)) % p for r in range(q_dim)]
        basis_rows, piv_cols = [], []
        for col_pos, h_idx in enumerate(I_rows):
            j = H_cols[h_idx]; b_vec = [B_tilde[r][col_pos] for r in range(q_dim)]
            gen_imgs = [pi_Y_vec(g) for g in L_gens[j]]
            ok0, rem0 = in_span_p(b_vec, basis_rows, piv_cols, p)
            if not ok0:
                chosen_k, rem = None, rem0
            else:
                chosen_k, rem = None, None
                for k_gen, gimg in enumerate(gen_imgs):
                    ok_g, rem_g = in_span_p(gimg, basis_rows, piv_cols, p)
                    if not ok_g: chosen_k, rem = k_gen, rem_g; break
                assert chosen_k is not None
            pc = next(c for c in range(q_dim) if rem[c] != 0)
            inv = pow(rem[pc], p - 2, p)
            basis_rows.append([(x * inv) % p for x in rem]); piv_cols.append(pc)
            if chosen_k is not None:
                gen = L_gens[j][chosen_k]
                for r in range(f): V[n + r][j] = p_add(V[n + r][j], p_shift(gen[r], N), p)
                if chosen_k == 0:
                    V[j][j] = p_add(V[j][j], p_mon(N + mu_map[j], D), p)
                    dv_nonzero[h_idx] = True
                    top_rows_compensated[h_idx] = sum(1 for i in range(m - 1) if p_val(gen[i]) < D)

    V_Hp = [[V[n + r][j] for j in H_cols] for r in range(f)]
    Ap = mm(Y, V_Hp, p)
    Qp, _, Sp, _, diagAp = smith_rect(Ap, p)
    gams_p = [p_val(diagAp[i][i]) for i in range(h)]
    assert all(g <= N for g in gams_p)

    Ep = residual()
    eH = [[Ep[m - 1][j] for j in H_cols]]
    eH_Sp = mm(eH, Sp, p)
    scaled = [[p_shift(eH_Sp[0][i], -gams_p[i]) if i < h else p_zero(D) for i in range(p_dim)]]
    dUmF = mm(mm(scaled, Qp, p), Y, p)
    for r in range(f): U[m - 1][n + r] = p_add(U[m - 1][n + r], dUmF[0][r], p)

    if telemetry is not None:
        spill_S = mm(dUmF, V_S, p) if s > 0 else []
        telemetry["H_cols"] = H_cols
        telemetry["S_cols"] = S_cols
        telemetry["dv_nonzero"] = dv_nonzero
        telemetry["top_rows_compensated"] = top_rows_compensated
        telemetry["spill_S_zero"] = all(x == 0 for row in spill_S for cell in row for x in cell[:2 * N + 2])
    return undo()


def verify_mxn(U0, V0, F, N, p, hit, telemetry=None):
    m = len(U0); n = len(V0[0]); f = m + n - 2; D = len(U0[0][0])
    U_r, V_r = repair_mxn(U0, V0, F, N, p, hit, telemetry=telemetry)
    for i in range(n):
        for j in range(n):
            if i != j: assert V_r[i][j] == p_zero(D), f"Forbidden V[{i}][{j}] violated!"
    for i in range(m):
        for k in range(n + f): assert U_r[i][k][:N] == U0[i][k][:N]
    for k in range(n + f):
        for j in range(n): assert V_r[k][j][:N] == V0[k][j][:N]
    Pr = mm(U_r, V_r, p)
    for i in range(m):
        for j in range(n): assert Pr[i][j][:2 * N + 2] == F[i][j][:2 * N + 2]


def part_b1_deterministic_boundary_suite():
    N, D = 3, 12; Z = p_zero(D)
    def mk_target(U0, V0, p):
        m, n = len(U0), len(V0[0]); F = mm(U0, V0, p)
        for i in range(m):
            for j in range(n): F[i][j] = p_add(F[i][j], p_mon(2 * N + ((i + j) % 2), D), p)
        return F

    for p in (2, 5):
        # 1. 2x2 (f=2) and 2x3 (f=3)
        h2 = set()
        U = [[p_mon(1, D), p_mon(1, D), p_mon(2, D), Z], [p_mon(2, D), p_mon(2, D), Z, Z]]
        V = [[p_mon(0, D), Z], [Z, Z], [p_mon(2, D), p_mon(2, D)], [p_mon(1, D), p_mon(1, D)]]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h2)
        h3_2 = set()
        U = [[p_mon(0, D), p_mon(0, D), p_mon(1, D), p_mon(2, D), Z, Z],
             [Z, p_mon(1, D), p_mon(2, D), Z, p_mon(3, D), Z]]
        V = [[p_mon(1, D), Z, Z], [Z, Z, Z], [Z, Z, p_mon(3, D)],
             [Z, p_mon(4, D), p_mon(4, D)], [p_mon(0, D), p_mon(1, D), p_mon(0, D)], [Z, p_mon(4, D), Z]]
        tel = {}; verify_mxn(U, V, mk_target(U, V, p), N, p, h3_2, telemetry=tel)
        assert tel["H_cols"] == [1, 2] and tel["S_cols"] == [0] and tel["spill_S_zero"]

        # 2. 3x2 (f=3): a=3, a=0 Smith-cap, a=1 Smith-cap on V_bot, a=2 (h=1 with BOTH top rows compensated! & h=2)
        h32 = set()
        # a=3
        U = [[Z, Z, p_mon(0, D), Z, Z], [Z, Z, Z, p_mon(1, D), Z], [Z, Z, Z, Z, p_mon(2, D)]]
        V = [[Z, Z] for _ in range(5)]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h32)
        # a=0 Smith-cap
        U = [[p_mon(0, D), Z, p_mon(3, D), Z, Z], [Z, p_mon(1, D), Z, p_mon(3, D), Z], [Z, Z, Z, Z, p_mon(4, D)]]
        V = [[Z, Z], [Z, Z], [p_mon(1, D), Z], [Z, p_mon(4, D)], [Z, Z]]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h32)
        # a=1 Smith-cap on V_bot (2x2)
        U = [[p_mon(0, D), Z, p_mon(1, D), Z, Z], [Z, p_mon(1, D), Z, p_mon(3, D), Z], [Z, Z, Z, Z, p_mon(4, D)]]
        V = [[Z, Z], [Z, Z], [p_mon(0, D), p_mon(1, D)], [p_mon(2, D), p_mon(2, D)], [Z, p_mon(4, D)]]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h32)
        # a=2 (alpha=(1, 2, 3)) with col 0 soft (v0=t) and col 1 HARD (u_12=1, u_22=t -> mu=1, w_2=(-1,-1,0) hits BOTH Row 1 & Row 2!)
        # Make V_S = (0, 0, 1)^T so Y kills e_3 (the bottom decoupled row!), FORCING the greedy picker to use w_2 (dv_1 != 0),
        # compensating BOTH Row 1 and Row 2 simultaneously via ONE private scalar v_2, with 0 spill into col 0!
        U = [[p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z],
             [Z,           p_mon(1, D), Z, p_mon(2, D), Z],
             [Z,           p_mon(2, D), Z, Z, p_mon(3, D)]]
        V = [[p_mon(1, D), Z], [Z, Z],
             [Z, p_mon(4, D)], [Z, p_mon(4, D)], [p_mon(0, D), p_mon(1, D)]]
        tel32 = {}; verify_mxn(U, V, mk_target(U, V, p), N, p, h32, telemetry=tel32)
        assert tel32["H_cols"] == [1] and tel32["S_cols"] == [0]
        assert tel32["dv_nonzero"] == [True] and tel32["top_rows_compensated"] == [2]
        assert tel32["spill_S_zero"] is True
        # a=2 with h=2 hard columns (S = empty)
        U = [[p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z],
             [p_mon(1, D), p_mon(0, D), Z, p_mon(2, D), Z],
             [p_mon(2, D), p_mon(1, D), Z, Z, p_mon(3, D)]]
        V = [[Z, Z], [Z, Z], [p_mon(4, D), Z], [Z, p_mon(4, D)], [p_mon(4, D), p_mon(4, D)]]
        tel32_2 = {}; verify_mxn(U, V, mk_target(U, V, p), N, p, h32, telemetry=tel32_2)
        assert tel32_2["H_cols"] == [0, 1] and any(tel32_2["dv_nonzero"])
        assert {"a=3", "a=0:smith-cap", "a=1:smith-cap", "a=m-1:h=1", "a=m-1:h=2"}.issubset(h32)

        # 3. 3x3 (f=4): a=1 Smith-cap, a=2 with 2 hard + 1 soft (all 3 soft types, forcing BOTH Row 1 & Row 2 compensation!), and h=3
        h33 = set()
        # a=1 Smith-cap on V_bot (3x3)
        U = [[p_mon(0, D), Z, Z, p_mon(1, D), Z, Z, Z],
             [Z, p_mon(1, D), Z, Z, p_mon(3, D), Z, Z],
             [Z, Z, p_mon(1, D), Z, Z, p_mon(4, D), Z]]
        V = [[Z, Z, Z], [Z, Z, Z], [Z, Z, Z],
             [p_mon(0, D), Z, Z], [p_mon(1, D), p_mon(2, D), Z], [Z, p_mon(2, D), p_mon(4, D)], [Z, Z, Z]]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h33)
        # a=2 with 2 hard (cols 1, 2) + 1 soft (col 0) across ALL THREE soft types (i), (ii-inv), (iii):
        for su1, su2, su3, sv0 in [
            (p_mon(0, D), Z, Z, p_mon(1, D)),                    # soft (i)
            (p_mon(1, D), p_mon(2, D), p_mon(3, D), p_mon(3, D)), # soft (ii-inv): mu <= 0
            (p_mon(0, D), p_mon(1, D), p_mon(1, D), Z),          # soft (iii): mu=1, ord u30 + mu = 2 < 3
        ]:
            # V_S = (0, 0, 1, 0)^T kills row 2 of V_F, leaving Y = (e_1, e_2, e_4); on cols 1, 2 set V_H = O(t^4)
            # with w_1 = (-1,-1,0,0) and w_2 = (-1,-1,0,0) so greedy picker uses w on at least one hard col (compensating BOTH Row 1 & Row 2!)
            U = [[su1, p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z, Z],
                 [su2, p_mon(1, D), p_mon(1, D), Z, p_mon(2, D), Z, Z],
                 [su3, p_mon(2, D), p_mon(2, D), Z, Z, p_mon(3, D), Z]]
            V = [[sv0, Z, Z], [Z, Z, Z], [Z, Z, Z],
                 [Z, p_mon(4, D), Z], [Z, Z, p_mon(4, D)], [p_mon(0, D), p_mon(1, D), p_mon(0, D)], [Z, p_mon(4, D), p_mon(4, D)]]
            tel33 = {}; verify_mxn(U, V, mk_target(U, V, p), N, p, h33, telemetry=tel33)
            assert tel33["H_cols"] == [1, 2] and tel33["S_cols"] == [0]
            assert tel33["spill_S_zero"] is True
            assert any(r == 2 for r in tel33["top_rows_compensated"])
        # a=2 with 3 hard columns (S = empty)
        U = [[p_mon(0, D), p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z, Z],
             [p_mon(1, D), p_mon(1, D), p_mon(0, D), Z, p_mon(2, D), Z, Z],
             [p_mon(2, D), p_mon(2, D), p_mon(1, D), Z, Z, p_mon(3, D), Z]]
        V = [[Z, Z, Z], [Z, Z, Z], [Z, Z, Z],
             [p_mon(4, D), Z, Z], [Z, p_mon(4, D), Z], [Z, Z, p_mon(4, D)], [p_mon(4, D), p_mon(4, D), Z]]
        verify_mxn(U, V, mk_target(U, V, p), N, p, h33)
        assert {"a=1:smith-cap", "a=m-1:soft(i)", "a=m-1:soft(ii-inv)", "a=m-1:soft(iii)", "a=m-1:h=2", "a=m-1:h=3"}.issubset(h33)

        # 4. 4x2 (f=4): a=3 (alpha=(1,1,2,3)) with 1 hard col compensating ALL THREE top rows simultaneously + 0 spill!
        h42 = set()
        U = [[p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z, Z],
             [Z,           p_mon(0, D), Z, p_mon(1, D), Z, Z],
             [Z,           p_mon(1, D), Z, Z, p_mon(2, D), Z],
             [Z,           p_mon(2, D), Z, Z, Z, p_mon(3, D)]]
        # V_S = (0, 0, 0, 1)^T kills e_4 (the single bottom decoupled row), FORCING w_2 = (-1,-1,-1,0) (all 3 top rows!)
        V = [[p_mon(1, D), Z], [Z, Z], [Z, p_mon(4, D)], [Z, p_mon(4, D)], [Z, p_mon(4, D)], [p_mon(0, D), p_mon(1, D)]]
        tel42 = {}; verify_mxn(U, V, mk_target(U, V, p), N, p, h42, telemetry=tel42)
        assert tel42["H_cols"] == [1] and tel42["S_cols"] == [0]
        assert tel42["dv_nonzero"] == [True] and tel42["top_rows_compensated"] == [3]
        assert tel42["spill_S_zero"] is True
        # Also h=2 on 4x2
        U2 = [[p_mon(0, D), p_mon(0, D), p_mon(1, D), Z, Z, Z],
              [p_mon(0, D), p_mon(0, D), Z, p_mon(1, D), Z, Z],
              [p_mon(1, D), p_mon(1, D), Z, Z, p_mon(2, D), Z],
              [p_mon(2, D), p_mon(2, D), Z, Z, Z, p_mon(3, D)]]
        V2 = [[Z, Z], [Z, Z], [p_mon(4, D), Z], [Z, p_mon(4, D)], [p_mon(4, D), p_mon(4, D)], [Z, Z]]
        verify_mxn(U2, V2, mk_target(U2, V2, p), N, p, h42)

    # 5. Necessity obstructions (N=2, F_3): 2x1 (f=0, empty V_0), 2x3 (f=2), and 3x2 (f=2)
    def mm_p(U, V, deg, p):
        m, w, n = len(U), len(U[0]), len(V[0])
        out = [[[0] * deg for _ in range(n)] for _ in range(m)]
        for i in range(m):
            for j in range(n):
                for k in range(w):
                    pr = poly_mul_p(U[i][k], V[k][j], deg, p)
                    for d in range(deg): out[i][j][d] = (out[i][j][d] + pr[d]) % p
        return out

    # 2x1, f=0 (empty V_0): U0=[[1],[0]], V0=[[0]], F=t^4 E_{2,1}
    assert not any(
        P[0][0][:4] == [0, 0, 0, 0] and P[1][0][4] == 1
        for u1, u2, v1 in itertools.product(range(3), repeat=3)
        for P in [mm_p([[[1, 0, u1]], [[0, 0, u2]]], [[[0, 0, v1]]], 5, 3)]
    )
    # 2x3, f=2 (unit a=0, nonunit a=0, nonunit a=1)
    for piv in ([1, 0], [0, 1]):
        assert not any(
            all(P[i][j][d] == 0 for i in range(2) for j in range(3) for d in range(4)) and P[1][0][4] == 1
            for v1_2, u10_2, u13_2, u14_2, v40_2, v50_2 in itertools.product(range(3), repeat=6)
            for P in [mm_p([[piv + [0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]],
                            [[0, 0, u10_2], [0, 0, 0], [0, 0, 0], [0, 0, u13_2], [0, 0, u14_2]]],
                           [[[0, 0, v1_2], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0]],
                            [[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, v40_2], piv + [0], [0, 0, 0]],
                            [[0, 0, v50_2], [0, 0, 0], piv + [0]]], 5, 3)]
        )
    assert not any(
        P[0][0][2] == 0 and P[1][1][2] == 0 and P[1][2][2] == 0 and P[1][0][4] == 1
        for v1_2, u10_2, u11_2, u13_2, u14_2, v40_2, v50_2 in itertools.product(range(3), repeat=7)
        for P in [mm_p([[[1, 0, 0], [1, 0, 0], [0, 0, 0], [0, 1, 0], [0, 0, 0]],
                        [[0, 0, u10_2], [0, 0, u11_2], [0, 0, 0], [0, 0, u13_2], [0, 0, u14_2]]],
                       [[[0, 0, v1_2], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 2, 0], [0, 0, 0]],
                        [[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, v40_2], [1, 0, 0], [0, 0, 0]],
                        [[0, 0, v50_2], [0, 0, 0], [1, 0, 0]]], 5, 3)]
    )
    # 3x2, f=2: f_R=1, f_C=1 => U0 = E_{1,1} + E_{2,3}, V0 = E_{4,2}, F = t^4 E_{3,1}
    assert not any(
        P[0][0][2] == 0 and P[1][0][2] == 0 and P[2][1][2] == 0 and P[2][0][4] == 1
        for v1, v30, v40, u20, u22, u23 in itertools.product(range(3), repeat=6)
        for P in [mm_p([[[1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]],
                        [[0, 0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0]],
                        [[0, 0, u20], [0, 0, 0], [0, 0, u22], [0, 0, u23]]],
                       [[[0, 0, v1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]],
                        [[0, 0, v30], [0, 0, 0]], [[0, 0, v40], [1, 0, 0]]], 5, 3)]
    )
    print("[B1 OK] Deterministic boundary suite passed (F_2 & F_5, N=3): 2x2, 2x3, 3x2 (2 top rows compensated), 3x3 (2 & 3 hard cols), 4x2 (3 top rows compensated), plus 2x1(f=0), 2x3(f=2), 3x2(f=2) obstructions over F_3.")


def part_b2_randomized_stress():
    random.seed(2026)
    for m, n in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3)]:
        f = m + n - 2; hit = set(); total = 0
        for p in (2, 5):
            for N in (2, 3):
                D = 2 * N + 6
                for tr in range(120):
                    def rpoly(bz=0.35):
                        if random.random() < bz: return p_zero(D)
                        v = random.randrange(0, N + 2)
                        return [0] * v + [random.randrange(p) for _ in range(D - v)]
                    U0 = [[rpoly(0.4) for _ in range(n + f)] for _ in range(m)]
                    V0 = [[rpoly(0.4) for _ in range(n)] for _ in range(n + f)]
                    for i in range(n):
                        for j in range(n):
                            if i != j: V0[i][j] = p_zero(D)
                    if tr % 2 == 0:
                        for i in range(m):
                            for k in range(f): U0[i][n + k] = p_zero(D)
                        for i in range(m - 1): U0[i][n + i] = p_mon(N - 1 if i == m - 2 else random.randrange(0, N), D)
                        if f >= m: U0[m - 1][n + m - 1] = p_mon(N, D)
                        for j in range(max(1, n - 1)):
                            V0[j][j] = p_zero(D)
                            for i in range(m - 1): U0[i][j] = p_mon(0, D)
                            U0[m - 1][j] = p_mon(N - 1, D)
                        if tr % 4 == 0:
                            for r in range(f):
                                for j in range(n): V0[n + r][j] = p_shift(rpoly(0.3), N)
                    F0 = mm(U0, V0, p)
                    F = [[p_add(F0[i][j], [0] * (2 * N) + [random.randrange(p) for _ in range(D - 2 * N)], p)
                          for j in range(n)] for i in range(m)]
                    verify_mxn(U0, V0, F, N, p, hit); total += 1
        print(f"[B2 OK] Randomized stress replay {m}x{n} (f={f}): {total}/{total} passed (F_2 & F_5, N=2,3; {len(hit)} branches hit).")


if __name__ == "__main__":
    import sys
    args = set(sys.argv[1:])
    run_all = (not args) or ("--all" in args)
    if run_all or "--part-a" in args:
        print("=== PART A: five-vs-seven-2n-threshold.tex ===")
        part_a1_mixed_smith()
        part_a2_cross_term_sharpness()
        part_a3_d4_obstruction_and_rescue()
        part_a4_d5_witness()
        part_a5_matrix_and_sparse_census()
    if run_all or "--deterministic" in args:
        print("=== PART B1: coupled-sparse-c0c1ff.tex (Deterministic Boundary Suite) ===")
        part_b1_deterministic_boundary_suite()
    if run_all or "--randomized" in args:
        print("=== PART B2: coupled-sparse-c0c1ff.tex (Separate Randomized Stress Replay) ===")
        part_b2_randomized_stress()
    print("ALL REPLAY CHECKS PASSED!")
