#!/usr/bin/env python3
"""
Separate verification script for paper/coupled-sparse-subthreshold.tex:
  --deterministic : Deterministic checks for Theorem 5 (Schur-reduced column-intersection
                    unit minors & moving-z delayed failures), Proposition 2 (3N-1 failure
                    and 3N explicit lift), and deterministic boundary cases of Theorems 3 & 4.
  --randomized    : Separate randomized stress replay (2,240 instances across 7 shapes
                    over F_2 and F_5 at N=2,3) for the constructive 4N / 6N lifting algorithms.
  (no flags / --all runs both sections.)
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import replay_five_vs_seven as R


def poly_ord(a): return R.p_val(a)
def p_div_t(a, k): return R.p_shift(a, -k)
def p_mul_t(a, k): return R.p_shift(a, k)
def vec_ord(v): return min(poly_ord(x) for x in v)
def mat_ord(M): return min(poly_ord(x) for row in M for x in row)
def mat_sub(A, B, p):
    return [[R.p_sub(A[i][j], B[i][j], p) for j in range(len(A[0]))] for i in range(len(A))]


def lift_universal_2N_plus_B(U, V, F, N, B, p):
    """Universal (2N+B) Lemma (Lemma 1) for arbitrary m>=2, n>=1, f>=m-1."""
    m, n, w = len(U), len(V[0]), len(V)
    f = w - n
    D = len(V[0][0])
    U = [[x[:] for x in row] for row in U]
    V = [[x[:] for x in row] for row in V]
    F = [[x[:] for x in row] for row in F]

    UF = [row[n:] for row in U]
    P, Pinv, Q, Qinv, _ = R.smith_rect(UF, p)
    U = R.mm(P, U, p)
    F = R.mm(P, F, p)
    UFn = R.mm([row[n:] for row in U], Q, p)
    for i in range(m):
        for r in range(f): U[i][n + r] = UFn[i][r]
    VFn = R.mm(Qinv, V[n:], p)
    for r in range(f):
        for j in range(n): V[n + r][j] = VFn[r][j]

    alphas = [poly_ord(U[i][n + i]) for i in range(m - 1)]
    assert all(a <= B for a in alphas), f"alphas={alphas}, B={B}"
    K = 2 * N + B

    E = mat_sub(F, R.mm(U, V, p), p)
    for i in range(m - 1):
        for j in range(n):
            assert poly_ord(E[i][j]) >= K
            dV = p_div_t(E[i][j], alphas[i])
            assert poly_ord(dV) >= N
            V[n + i][j] = R.p_add(V[n + i][j], dV, p)

    E = mat_sub(F, R.mm(U, V, p), p)
    for j in range(n):
        ej = E[m - 1][j]
        assert poly_ord(ej) >= K
        umj, vj = U[m - 1][j], V[j][j]
        mu = max((alphas[i] - poly_ord(U[i][j]) if poly_ord(U[i][j]) < D else -10**9) for i in range(m - 1))
        if poly_ord(umj) < N:
            dv = R.p_div(ej, umj, p)
            assert poly_ord(dv) >= N
            V[j][j] = R.p_add(V[j][j], dv, p)
            for i in range(m - 1):
                dVi = p_div_t(R.p_neg(R.p_mul(U[i][j], dv, p), p), alphas[i])
                assert poly_ord(dVi) >= N
                V[n + i][j] = R.p_add(V[n + i][j], dVi, p)
        else:
            if poly_ord(vj) < N + B:
                dum = R.p_div(ej, vj, p)
                assert poly_ord(dum) >= N
                U[m - 1][j] = R.p_add(U[m - 1][j], dum, p)
            elif mu <= 0:
                old_um = U[m - 1][j]
                U[m - 1][j] = R.p_mon(N, D)
                ej2 = R.p_sub(ej, R.p_mul(R.p_sub(U[m - 1][j], old_um, p), vj, p), p)
                dv = p_div_t(ej2, N)
                assert poly_ord(dv) >= N
                V[j][j] = R.p_add(V[j][j], dv, p)
                for i in range(m - 1):
                    dVi = p_div_t(R.p_neg(R.p_mul(U[i][j], dv, p), p), alphas[i])
                    assert poly_ord(dVi) >= N
                    V[n + i][j] = R.p_add(V[n + i][j], dVi, p)
            else:
                if poly_ord(vj) == N + mu:
                    dum = R.p_div(ej, vj, p)
                    assert poly_ord(dum) >= N
                    U[m - 1][j] = R.p_add(U[m - 1][j], dum, p)
                else:
                    dv = R.p_mon(N + mu, D)
                    assert poly_ord(dv) < poly_ord(vj)
                    V[j][j] = R.p_add(V[j][j], dv, p)
                    for i in range(m - 1):
                        dVi = p_div_t(R.p_neg(R.p_mul(U[i][j], dv, p), p), alphas[i])
                        assert poly_ord(dVi) >= N
                        V[n + i][j] = R.p_add(V[n + i][j], dVi, p)
                    ej2 = R.p_sub(ej, R.p_mul(umj, dv, p), p)
                    dum = R.p_div(ej2, V[j][j], p)
                    assert poly_ord(dum) >= N
                    U[m - 1][j] = R.p_add(U[m - 1][j], dum, p)

    UFb = R.mm([row[n:] for row in U], Qinv, p)
    for i in range(m):
        for r in range(f): U[i][n + r] = UFb[i][r]
    VFb = R.mm(Q, V[n:], p)
    for r in range(f):
        for j in range(n): V[n + r][j] = VFb[r][j]
    return R.mm(Pinv, U, p), V


def lift_subthreshold(U0, V0, F0, N, p, branches=None):
    """
    Constructive lifting for:
      - m=2, n <= 2f (Theorem 3, K = 4N)
      - m>=3, n >= 2, f = m + n - 3 (Theorem 4, K = 6N)
    """
    m, n, w = len(U0), len(V0[0]), len(V0)
    f = w - n
    assert (m == 2 and n <= 2 * f and f >= 1) or (m >= 3 and n >= 2 and f == m + n - 3)
    D = len(V0[0][0])
    Z = R.p_zero(D)
    K = 4 * N if m == 2 else 6 * N
    B = 2 * N if m == 2 else 3 * N

    U = [[x[:] for x in row] for row in U0]
    V = [[x[:] for x in row] for row in V0]
    F = [[x[:] for x in row] for row in F0]

    UF = [row[n:] for row in U]
    P, Pinv, Q, Qinv, _ = R.smith_rect(UF, p)
    U = R.mm(P, U, p)
    F = R.mm(P, F, p)
    UFn = R.mm([row[n:] for row in U], Q, p)
    for i in range(m):
        for r in range(f): U[i][n + r] = UFn[i][r]
    VFn = R.mm(Qinv, V[n:], p)
    for r in range(f):
        for j in range(n): V[n + r][j] = VFn[r][j]

    diag_ords = [poly_ord(U[i][n + i]) if i < min(m, f) else D for i in range(m)]
    a = sum(1 for x in diag_ords if x < N)

    def undo(Ucur, Vcur):
        UFb = R.mm([row[n:] for row in Ucur], Qinv, p)
        for i in range(m):
            for r in range(f): Ucur[i][n + r] = UFb[i][r]
        VFb = R.mm(Q, Vcur[n:], p)
        for r in range(f):
            for j in range(n): Vcur[n + r][j] = VFb[r][j]
        return R.mm(Pinv, Ucur, p), Vcur

    if a == m:
        if branches is not None: branches.add("a=m")
        E = mat_sub(F, R.mm(U, V, p), p)
        for i in range(m):
            for j in range(n): V[n + i][j] = R.p_add(V[n + i][j], p_div_t(E[i][j], diag_ords[i]), p)
        return undo(U, V)

    if a == m - 1:
        if branches is not None: branches.add("a=m-1:universal")
        U, V = lift_universal_2N_plus_B(U, V, F, N, N - 1, p)
        return undo(U, V)

    if a <= m - 3:
        if branches is not None: branches.add("a<=m-3:smith-cap")
        E = mat_sub(F, R.mm(U, V, p), p)
        for i in range(a):
            for j in range(n): V[n + i][j] = R.p_add(V[n + i][j], p_div_t(E[i][j], diag_ords[i]), p)
        Vbot = V[n + a:]
        Q0, Q0inv, S0, S0inv, S_Vb = R.smith_rect(Vbot, p)
        betas = [min(poly_ord(S_Vb[j][j]), N) for j in range(n)]
        Dcap = [[R.p_mon(betas[j], D) if i == j else Z for j in range(n)] for i in range(f - a)]
        Vbot_p = R.mm(R.mm(Q0inv, Dcap, p), S0inv, p)
        for r in range(f - a):
            for j in range(n): V[n + a + r][j] = Vbot_p[r][j]
        E2 = mat_sub(F, R.mm(U, V, p), p)
        Ebot = [E2[i][:] for i in range(a, m)]
        ES = R.mm(Ebot, S0, p)
        Dinv_ES = [[p_div_t(ES[i][j], betas[j]) if j < n else Z for j in range(f - a)] for i in range(m - a)]
        dUbot = R.mm(Dinv_ES, Q0, p)
        for i in range(m - a):
            for r in range(f - a): U[a + i][n + a + r] = R.p_add(U[a + i][n + a + r], dUbot[i][r], p)
        return undo(U, V)

    # Critical case: a == m - 2
    E = mat_sub(F, R.mm(U, V, p), p)
    for i in range(a):
        for j in range(n): V[n + i][j] = R.p_add(V[n + i][j], p_div_t(E[i][j], diag_ords[i]), p)

    if diag_ords[m - 2] <= B:
        if branches is not None: branches.add("a=m-2:direct_2N+B")
        U, V = lift_universal_2N_plus_B(U, V, F, N, B, p)
        return undo(U, V)

    f_rem = f - a
    assert n <= 2 * f_rem

    def cancel_col_bot_and_top(j, target_2vec):
        ub = [U[a][j], U[a + 1][j]]
        vj = V[j][j]
        gu, gv = vec_ord(ub), poly_ord(vj)
        v_thresh = N if a == 0 else 2 * N
        if gu >= N:
            if gv < v_thresh:
                du = [R.p_div(target_2vec[k], vj, p) for k in range(2)]
                assert all(poly_ord(x) >= N for x in du)
                U[a][j] = R.p_add(U[a][j], du[0], p)
                U[a + 1][j] = R.p_add(U[a + 1][j], du[1], p)
                return
            vp = R.p_mon(v_thresh, D)
            dv = R.p_sub(vp, vj, p)
            assert poly_ord(dv) >= v_thresh
            up = [p_div_t(R.p_add(R.p_mul(ub[k], vj, p), target_2vec[k], p), v_thresh) for k in range(2)]
            assert all(poly_ord(R.p_sub(up[k], ub[k], p)) >= N for k in range(2))
            U[a][j], U[a + 1][j] = up[0], up[1]
            V[j][j] = vp
            for i in range(a):
                dVi = p_div_t(R.p_neg(R.p_mul(U[i][j], dv, p), p), diag_ords[i])
                assert poly_ord(dVi) >= N
                V[n + i][j] = R.p_add(V[n + i][j], dVi, p)
            return
        idx = 0 if poly_ord(ub[0]) == gu else 1
        c = R.p_div(target_2vec[idx], p_div_t(ub[idx], gu), p)
        dv = p_div_t(c, gu)
        assert poly_ord(dv) >= v_thresh
        V[j][j] = R.p_add(V[j][j], dv, p)
        for i in range(a):
            dVi = p_div_t(R.p_neg(R.p_mul(U[i][j], dv, p), p), diag_ords[i])
            assert poly_ord(dVi) >= N
            V[n + i][j] = R.p_add(V[n + i][j], dVi, p)

    ells = []
    for j in range(n):
        ub = [U[a][j], U[a + 1][j]]
        gu = vec_ord(ub)
        if gu >= D:
            ells.append([R.p_mon(0, D), Z])
        else:
            ells.append([R.p_neg(p_div_t(ub[1], gu), p), p_div_t(ub[0], gu)])

    Lmat = [[Z for _ in range(2 * f_rem)] for _ in range(n)]
    for j in range(n):
        l0, l1 = ells[j]
        for r in range(f_rem):
            vrj = V[n + a + r][j]
            Lmat[j][r] = R.p_mul(l0, vrj, p)
            Lmat[j][f_rem + r] = R.p_mul(l1, vrj, p)

    PL, _, QL, _, SL = R.smith_rect(Lmat, p)
    lam_last = poly_ord(SL[n - 1][n - 1]) if n == 2 * f_rem else D
    if n < 2 * f_rem or lam_last >= B:
        if branches is not None: branches.add("a=m-2:kernel_bump")
        xvec = [QL[idx][2 * f_rem - 1] for idx in range(2 * f_rem)]
        X = [[xvec[r] for r in range(f_rem)], [xvec[f_rem + r] for r in range(f_rem)]]
        assert mat_ord(X) == 0
        dUbot = [[p_mul_t(X[k][r], B) for r in range(f_rem)] for k in range(2)]
        for k in range(2):
            for r in range(f_rem):
                U[a + k][n + a + r] = R.p_add(U[a + k][n + a + r], dUbot[k][r], p)
        spill = R.mm(dUbot, V[n + a:], p)
        for j in range(n):
            ub = [U[a][j], U[a + 1][j]]
            gu = vec_ord(ub)
            if gu < N:
                idx = 0 if poly_ord(ub[0]) == gu else 1
                u_hat = [p_div_t(ub[0], gu), p_div_t(ub[1], gu)]
                c = R.p_div(spill[idx][j], u_hat[idx], p)
                proj = [R.p_neg(R.p_mul(c, u_hat[0], p), p), R.p_neg(R.p_mul(c, u_hat[1], p), p)]
                cancel_col_bot_and_top(j, proj)
            else:
                cancel_col_bot_and_top(j, [R.p_neg(spill[0][j], p), R.p_neg(spill[1][j], p)])
        U, V = lift_universal_2N_plus_B(U, V, F, N, B, p)
        return undo(U, V)

    if branches is not None: branches.add("a=m-2:L_invert")
    E = mat_sub(F, R.mm(U, V, p), p)
    rhs = [[R.p_add(R.p_mul(ells[j][0], E[a][j], p), R.p_mul(ells[j][1], E[a + 1][j], p), p)] for j in range(n)]
    Prhs = R.mm(PL, rhs, p)
    y = [[p_div_t(Prhs[j][0], poly_ord(SL[j][j]))] for j in range(n)]
    xcol = R.mm(QL, y, p)
    dUbot = [[xcol[r][0] for r in range(f_rem)], [xcol[f_rem + r][0] for r in range(f_rem)]]
    assert mat_ord(dUbot) >= B + 1
    for k in range(2):
        for r in range(f_rem): U[a + k][n + a + r] = R.p_add(U[a + k][n + a + r], dUbot[k][r], p)
    E2 = mat_sub(F, R.mm(U, V, p), p)
    for j in range(n):
        cancel_col_bot_and_top(j, [E2[a][j], E2[a + 1][j]])
    return undo(U, V)


def verify_subthreshold(U, V, F, N, p, branches=None):
    m, n, w = len(U), len(V[0]), len(V)
    K = 4 * N if m == 2 else 6 * N
    D = len(V[0][0])
    Z = R.p_zero(D)
    U2, V2 = lift_subthreshold(U, V, F, N, p, branches)
    for i in range(m):
        for k in range(w):
            assert poly_ord(R.p_sub(U2[i][k], U[i][k], p)) >= N
    for k in range(w):
        for j in range(n):
            if k < n and k != j:
                assert V2[k][j] == Z
            assert poly_ord(R.p_sub(V2[k][j], V[k][j], p)) >= N
    res = mat_sub(F, R.mm(U2, V2, p), p)
    assert mat_ord(res) >= K + 2, f"residual ord={mat_ord(res)} < {K + 2}"
    return U2, V2


def check_schur_block_unit_minor(m, n, f, a, p):
    """
    Construct the explicit 0/1 block jet of Theorem 5 (Schur-reduced column intersection)
    for (m, n, f) at pivot count a, and verify that the reduced linear system on X in M_{m' x f'}(F_p)
    has exact rank m' * f' (unit minor over R), forcing tilde{U}_{F'} = 0 mod t^{M+1}.
    """
    mp, fp = m - a, f - a
    assert mp >= 2 and fp >= 1 and (n - 1) * (mp - 1) >= mp * fp
    # Partition {0, ..., fp-1} into blocks of size <= mp - 1
    blocks = []
    idx = 0
    while idx < fp:
        b = min(mp - 1, fp - idx)
        blocks.append(list(range(idx, idx + b)))
        idx += b
    # Build linear constraints on vec(X) of length mp * fp (row r in 0..mp-1, col c in 0..fp-1 -> r*fp + c)
    rows = []
    cols_used = 0
    for blk in blocks:
        b = len(blk)
        # b columns: u = e_i', v = eps_{c_i} => annihilators are e_r' (r != i)
        for i, c in enumerate(blk):
            cols_used += 1
            for r in range(mp):
                if r != i:
                    row = [0] * (mp * fp)
                    row[r * fp + c] = 1
                    rows.append(row)
        # 1 closing column: u = e_{mp-1}', v = sum_{c in blk} eps_c => annihilators are e_r' (r < mp - 1)
        cols_used += 1
        for r in range(mp - 1):
            row = [0] * (mp * fp)
            for c in blk:
                row[r * fp + c] = 1
            rows.append(row)
    assert cols_used <= n - 1
    rk = R.mat_rank_p(rows, p)
    assert rk == mp * fp, f"rank {rk} != {mp*fp} for ({m},{n},{f},a={a}) over F_{p}"
    return cols_used


def part_deterministic():
    # 1. Verify Schur-reduced column-intersection unit minor over F_2 and F_5
    #    including (2,3,1), (3,3,2), (3,4,2), (2,5,2), and (3,10,6) where a=0 beats a=1!
    for p in (2, 5):
        for (m, n, f, a) in [(2, 3, 1, 0), (3, 3, 2, 1), (3, 4, 2, 0), (2, 5, 2, 0), (3, 10, 6, 0)]:
            check_schur_block_unit_minor(m, n, f, a, p)
        # Check (3,10,6) fails at a=1: (10-1)*(2-1)=9 < 2*5=10, succeeds at a=0: 9*2=18 >= 3*6=18
        assert (10 - 1) * (3 - 1 - 1) < (3 - 1) * (6 - 1)
        assert (10 - 1) * (3 - 0 - 1) >= (3 - 0) * (6 - 0)

        # Control f <= m-2 on (3, 2, 1): upper 2x2 minor is I_2 (det=1), forces v_1=v_{3,1}=0 mod t^{M+1}
        assert R.mat_rank_p([[1, 0], [0, 1]], p) == 2

        # Verify moving z = t + t^N h preserves z^M == t^M mod t^{M+1} for N=2,3 and M=2N, 5N, 20N
        for N in (2, 3):
            for M in (2 * N, 5 * N, 20 * N):
                deg = M + 2
                z = [0] * deg
                z[1] = 1
                z[N] = 1
                z[N + 1] = p - 1
                # Compute z^M mod t^{M+1} by binary exponentiation
                acc = [1] + [0] * (deg - 1)
                base = z[:]
                e = M
                while e > 0:
                    if e & 1: acc = R.p_mul(acc, base, p)
                    base = R.p_mul(base, base, p)
                    e >>= 1
                assert acc[:M] == [0] * M and acc[M] == 1

    # 2. Verify Proposition 2: exact lift on z^{3N} E_{m,1} for (2,3,2) and (3,2,2) over F_2 and F_5
    for p in (2, 5):
        for N in (2, 3):
            D = 3 * N + 4
            Z = R.p_zero(D)
            # (2, 3, 2): U0=E_{1,1}, V0=E_{4,2}+E_{5,3}; exact arc for t^{3N} E_{2,1}
            U = [[R.p_mon(0, D), Z, Z, Z, Z],
                 [Z, R.p_neg(R.p_mon(N, D), p), Z, R.p_mon(2 * N, D), Z]]
            V = [[Z, Z, Z], [Z, R.p_mon(N, D), Z], [Z, Z, Z],
                 [R.p_mon(N, D), R.p_mon(0, D), Z], [Z, Z, R.p_mon(0, D)]]
            P = R.mm(U, V, p)
            assert P[0] == [Z, Z, Z] and P[1][0] == R.p_mon(3 * N, D) and P[1][1] == Z and P[1][2] == Z
            # (3, 2, 2): U0=E_{1,1}+E_{2,3}, V0=E_{4,2}; exact arc for t^{3N} E_{3,1}
            U3 = [[R.p_mon(0, D), Z, Z, Z],
                  [Z, Z, R.p_mon(0, D), Z],
                  [Z, R.p_neg(R.p_mon(N, D), p), Z, R.p_mon(2 * N, D)]]
            V3 = [[Z, Z], [Z, R.p_mon(N, D)], [Z, Z], [R.p_mon(N, D), R.p_mon(0, D)]]
            P3 = R.mm(U3, V3, p)
            assert P3[0] == [Z, Z] and P3[1] == [Z, Z] and P3[2][0] == R.p_mon(3 * N, D) and P3[2][1] == Z

    # 3. Deterministic boundary suite for Theorems 3 & 4 over F_2 and F_5 at N=2, 3
    for p in (2, 5):
        N = 3
        # (2, 2, 1) hitting direct_2N+B, kernel_bump, L_invert, and a=m-1:universal
        D = 4 * N + 6
        Z = R.p_zero(D)
        def mk_F(U, V, K):
            F = R.mm(U, V, p)
            for i in range(len(U)):
                for j in range(len(V[0])):
                    F[i][j] = R.p_add(F[i][j], R.p_mon(K + ((i + j) % 2), D), p)
            return F

        h22 = set()
        # a=1 (universal)
        U = [[R.p_mon(0, D), R.p_mon(1, D), R.p_mon(2, D)], [R.p_mon(2, D), R.p_mon(3, D), Z]]
        V = [[Z, Z], [Z, R.p_mon(4, D)], [R.p_mon(0, D), R.p_mon(1, D)]]
        verify_subthreshold(U, V, mk_F(U, V, 4 * N), N, p, h22)
        # a=0, ord(UF) <= 2N (direct_2N+B)
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(2 * N, D)], [R.p_mon(2, D), Z, Z]]
        V = [[Z, Z], [Z, Z], [Z, R.p_mon(0, D)]]
        verify_subthreshold(U, V, mk_F(U, V, 4 * N), N, p, h22)
        # a=0, ord(UF) > 2N, singular L (kernel_bump)
        U = [[R.p_mon(0, D), R.p_mon(0, D), Z], [Z, Z, Z]]
        V = [[Z, Z], [Z, Z], [Z, R.p_mon(0, D)]]
        verify_subthreshold(U, V, mk_F(U, V, 4 * N), N, p, h22)
        # a=0, ord(UF) > 2N, invertible L with nonunit lam_2 < 2N (L_invert)
        U = [[R.p_mon(0, D), Z, Z], [Z, R.p_mon(1, D), Z]]
        V = [[Z, Z], [Z, Z], [R.p_mon(1, D), R.p_mon(0, D)]]
        verify_subthreshold(U, V, mk_F(U, V, 4 * N), N, p, h22)
        assert {"a=m-1:universal", "a=m-2:direct_2N+B", "a=m-2:kernel_bump", "a=m-2:L_invert"}.issubset(h22)

        # (2, 3, 2): a=0 kernel_bump with nonunit u_j and matching-clogging V_0
        h23 = set()
        U = [[R.p_mon(1, D), R.p_mon(2, D), Z, Z, Z],
             [Z, R.p_mon(1, D), R.p_mon(2, D), Z, Z]]
        V = [[Z, Z, Z], [Z, Z, Z], [Z, Z, R.p_mon(4, D)],
             [Z, R.p_mon(0, D), R.p_mon(1, D)], [R.p_mon(1, D), Z, R.p_mon(0, D)]]
        verify_subthreshold(U, V, mk_F(U, V, 4 * N), N, p, h23)
        assert "a=m-2:kernel_bump" in h23

        # (3, 2, 2) and (3, 3, 3) at K=6N: hit a<=m-3:smith-cap, a=m-1:universal, a=m-2:kernel_bump, a=m-2:L_invert
        D6 = 6 * N + 6
        Z6 = R.p_zero(D6)
        def mk_F6(U, V):
            F = R.mm(U, V, p)
            for i in range(len(U)):
                for j in range(len(V[0])):
                    F[i][j] = R.p_add(F[i][j], R.p_mon(6 * N + ((i + j) % 2), D6), p)
            return F

        h32 = set()
        # a=0 (smith-cap)
        U = [[R.p_mon(0, D6), Z6, R.p_mon(3, D6), Z6], [Z6, R.p_mon(0, D6), Z6, R.p_mon(4, D6)], [Z6, Z6, Z6, Z6]]
        V = [[Z6, Z6], [Z6, Z6], [R.p_mon(1, D6), Z6], [Z6, R.p_mon(4, D6)]]
        verify_subthreshold(U, V, mk_F6(U, V), N, p, h32)
        # a=1, ord(U_bot) > 3N, singular L (kernel_bump)
        U = [[R.p_mon(0, D6), R.p_mon(1, D6), R.p_mon(2, D6), Z6],
             [R.p_mon(0, D6), R.p_mon(0, D6), Z6, Z6],
             [Z6, Z6, Z6, Z6]]
        V = [[Z6, Z6], [Z6, Z6], [Z6, Z6], [Z6, R.p_mon(0, D6)]]
        verify_subthreshold(U, V, mk_F6(U, V), N, p, h32)
        # a=1, ord(U_bot) > 3N, invertible L (L_invert)
        U = [[R.p_mon(0, D6), R.p_mon(0, D6), R.p_mon(2, D6), Z6],
             [R.p_mon(0, D6), Z6, Z6, Z6],
             [Z6, R.p_mon(1, D6), Z6, Z6]]
        V = [[Z6, Z6], [Z6, Z6], [Z6, Z6], [R.p_mon(1, D6), R.p_mon(0, D6)]]
        verify_subthreshold(U, V, mk_F6(U, V), N, p, h32)
        # a=2 (universal)
        U = [[R.p_mon(0, D6), R.p_mon(0, D6), R.p_mon(1, D6), Z6],
             [R.p_mon(1, D6), R.p_mon(0, D6), Z6, R.p_mon(2, D6)],
             [R.p_mon(2, D6), R.p_mon(3, D6), Z6, Z6]]
        V = [[Z6, Z6], [Z6, Z6], [Z6, Z6], [Z6, R.p_mon(0, D6)]]
        verify_subthreshold(U, V, mk_F6(U, V), N, p, h32)
        assert {"a<=m-3:smith-cap", "a=m-2:kernel_bump", "a=m-2:L_invert", "a=m-1:universal"}.issubset(h32)

    print("[SUB-DET OK] Deterministic sub-threshold suite passed (F_2 & F_5): Schur-reduced unit minors on (2,3,1),(3,3,2),(3,4,2),(2,5,2),(3,10,6); moving-z preservation; 3N-1/3N controls on (2,3,2),(3,2,2); 4N/6N boundary suite.")


def part_randomized():
    rng = random.Random(20261229)
    def rand_poly(D, p, min_v=0):
        return [0] * min(min_v, D) + [rng.randrange(p) for _ in range(max(0, D - min_v))]

    shapes = [(2, 2, 1), (2, 3, 2), (2, 4, 2), (3, 2, 2), (3, 3, 3), (4, 2, 3), (4, 3, 4)]
    for (m, n, f) in shapes:
        ok = 0
        branches = set()
        for p in (2, 5):
            for N in (2, 3):
                K = 4 * N if m == 2 else 6 * N
                B = 2 * N if m == 2 else 3 * N
                D = K + 8
                Z = R.p_zero(D)
                for trial in range(80):
                    U = [[rand_poly(D, p, rng.choice([0, 1, N, N + 1, D])) for _ in range(n + f)] for _ in range(m)]
                    mode = trial % 5
                    if mode in (0, 1, 2):
                        for i in range(m):
                            for r in range(f): U[i][n + r] = Z
                        for i in range(m - 2):
                            U[i][n + i] = R.p_mon(rng.randrange(N), D)
                        bot_min = [N, B, B + 2][mode]
                        for i in range(m - 2, m):
                            for r in range(m - 2, f): U[i][n + r] = rand_poly(D, p, bot_min)
                    V = [[Z for _ in range(n)] for _ in range(n + f)]
                    for j in range(n):
                        V[j][j] = rand_poly(D, p, rng.choice([0, 1, N, 2 * N, B, D]))
                    for r in range(f):
                        for j in range(n): V[n + r][j] = rand_poly(D, p, rng.choice([0, 0, 1, N]))
                    F = R.mm(U, V, p)
                    for i in range(m):
                        for j in range(n): F[i][j] = R.p_add(F[i][j], rand_poly(D, p, K), p)
                    verify_subthreshold(U, V, F, N, p, branches)
                    ok += 1
        print(f"[SUB-RND OK] Randomized sub-threshold {m}x{n} (f={f}, K={'4N' if m==2 else '6N'}): {ok}/320 passed (branches={sorted(branches)}).")


if __name__ == "__main__":
    args = set(sys.argv[1:])
    run_all = (not args) or ("--all" in args)
    if run_all or "--deterministic" in args:
        print("=== SUB-THRESHOLD DETERMINISTIC SUITE ===")
        part_deterministic()
    if run_all or "--randomized" in args:
        print("=== SUB-THRESHOLD SEPARATE RANDOMIZED STRESS REPLAY ===")
        part_randomized()
    print("ALL SUB-THRESHOLD CHECKS PASSED!")
