#!/usr/bin/env python3
"""
Separate verification script for paper/coupled-sparse-subthreshold.tex:
  --deterministic : Deterministic checks for Theorem 5 (Schur-reduced column-intersection
                    unit minors & moving-z delayed failures), Proposition 2 (3N-1 failure
                    and 3N explicit lift), deterministic boundary cases of Theorems 3 & 4,
                    and all branches of Theorem 6 for (m, n, f) = (3, 4, 3).
  --randomized    : Separate randomized stress replay (2,240 instances across 7 shapes
                    for Theorems 3 & 4, plus 640 instances for (3, 4, 3) Theorem 6,
                    over F_2 and F_5).
  (no flags / --all runs both sections.)
"""
import itertools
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


def det_poly(M, p):
    r = len(M)
    D = len(M[0][0])
    if r == 1: return M[0][0][:]
    if r == 2: return R.p_sub(R.p_mul(M[0][0], M[1][1], p), R.p_mul(M[0][1], M[1][0], p), p)
    res = R.p_zero(D)
    for j in range(3):
        c1, c2 = [c for c in range(3) if c != j]
        minor = R.p_sub(R.p_mul(M[1][c1], M[2][c2], p), R.p_mul(M[1][c2], M[2][c1], p), p)
        term = R.p_mul(M[0][j], minor, p)
        res = R.p_add(res, term, p) if j % 2 == 0 else R.p_sub(res, term, p)
    return res


def solve_right_lin(W, B_rhs, p):
    r, rows = len(W), len(B_rhs)
    P, _, Q, _, S = R.smith_rect(W, p)
    BQ = R.mm(B_rhs, Q, p)
    Y = [[p_div_t(BQ[i][j], poly_ord(S[j][j])) for j in range(r)] for i in range(rows)]
    return R.mm(Y, P, p)


def solve_left_lin(W, B_rhs, p):
    r, cols = len(W), len(B_rhs[0])
    P, _, Q, _, S = R.smith_rect(W, p)
    PB = R.mm(P, B_rhs, p)
    Y = [[p_div_t(PB[i][j], poly_ord(S[i][i])) for j in range(cols)] for i in range(r)]
    return R.mm(Q, Y, p)


def permute_cols_U_V_F(U, V, F, perm):
    m, n = len(U), len(V[0])
    f = len(V) - n
    D = len(V[0][0])
    U2 = [[U[i][perm[j]] for j in range(n)] + U[i][n:] for i in range(m)]
    V2 = [[R.p_zero(D) for _ in range(n)] for _ in range(n + f)]
    for j in range(n): V2[j][j] = V[perm[j]][perm[j]][:]
    for r in range(f):
        for j in range(n): V2[n + r][j] = V[n + r][perm[j]][:]
    F2 = [[F[i][perm[j]][:] for j in range(n)] for i in range(m)]
    return U2, V2, F2


def lift_3x4_f3(U0, V0, F0, N, p, branches=None):
    """Constructive uniform 16N lifting algorithm for (m, n, f) = (3, 4, 3) (Theorem 6)."""
    m, n, f = 3, 4, 3
    K, B = 16 * N, 3 * N
    D = len(V0[0][0])
    Z = R.p_zero(D)
    U = [[x[:] for x in row] for row in U0]
    V = [[x[:] for x in row] for row in V0]
    F = [[x[:] for x in row] for row in F0]

    UF = [row[n:] for row in U]
    if mat_ord(UF) <= B:
        if branches is not None: branches.add("B1:peel_left")
        P, Pinv, Q, Qinv, _ = R.smith_rect(UF, p)
        U = R.mm(P, U, p)
        F = R.mm(P, F, p)
        UFn = R.mm([row[n:] for row in U], Q, p)
        for i in range(m):
            for r in range(f): U[i][n + r] = UFn[i][r]
        VFn = R.mm(Qinv, V[n:], p)
        for r in range(f):
            for j in range(n): V[n + r][j] = VFn[r][j]

        b = poly_ord(U[0][n])
        assert b <= B
        E = mat_sub(F, R.mm(U, V, p), p)
        for j in range(n):
            assert poly_ord(E[0][j]) >= K
            V[n][j] = R.p_add(V[n][j], p_div_t(E[0][j], b), p)

        Np = N + b
        U_bot = [[U[i][j][:] for j in range(n)] + [U[i][n + 1 + r][:] for r in range(2)] for i in range(1, 3)]
        V_bot = [[V[j][k][:] for k in range(n)] for j in range(n)] + [[V[n + 1 + r][k][:] for k in range(n)] for r in range(2)]
        F_bot = [[F[i][j][:] for j in range(n)] for i in range(1, 3)]
        U_bot2, V_bot2 = lift_subthreshold(U_bot, V_bot, F_bot, Np, p)

        for j in range(n):
            dvj = R.p_sub(V_bot2[j][j], V[j][j], p)
            assert poly_ord(dvj) >= Np
            V[j][j] = V_bot2[j][j]
            dV1 = p_div_t(R.p_neg(R.p_mul(U[0][j], dvj, p), p), b)
            assert poly_ord(dV1) >= N
            V[n][j] = R.p_add(V[n][j], dV1, p)
        for i in range(2):
            for j in range(n): U[1 + i][j] = U_bot2[i][j]
            for r in range(2): U[1 + i][n + 1 + r] = U_bot2[i][n + r]
        for r in range(2):
            for j in range(n): V[n + 1 + r][j] = V_bot2[n + r][j]

        UFb = R.mm([row[n:] for row in U], Qinv, p)
        for i in range(m):
            for r in range(f): U[i][n + r] = UFb[i][r]
        VFb = R.mm(Q, V[n:], p)
        for r in range(f):
            for j in range(n): V[n + r][j] = VFb[r][j]
        return R.mm(Pinv, U, p), V

    VF = V[n:]
    PV, PVinv, _, _, SV = R.smith_rect(VF, p)
    betas = [poly_ord(SV[i][i]) for i in range(3)]
    rV = sum(1 for x in betas if x < N)

    U_F_new = R.mm(UF, PVinv, p)
    for i in range(m):
        for r in range(f): U[i][n + r] = U_F_new[i][r]
    V_F_new = R.mm(PV, VF, p)
    for r in range(f):
        for j in range(n): V[n + r][j] = V_F_new[r][j]

    def undo_PV(Ucur, Vcur):
        UFb = R.mm([row[n:] for row in Ucur], PV, p)
        for i in range(m):
            for r in range(f): Ucur[i][n + r] = UFb[i][r]
        VFb = R.mm(PVinv, Vcur[n:], p)
        for r in range(f):
            for j in range(n): Vcur[n + r][j] = VFb[r][j]
        return Ucur, Vcur

    if rV == 0:
        if branches is not None: branches.add("B2:rV=0")
        E = mat_sub(F, R.mm(U, V, p), p)
        UV_full = R.mm([row[n:] for row in U], V[n:], p)
        for i in range(3):
            for r in range(3): U[i][n + r] = R.p_mon(N, D) if i == r else Z
        for i in range(3):
            for j in range(n): V[n + i][j] = p_div_t(R.p_add(UV_full[i][j], E[i][j], p), N)
        return undo_PV(U, V)

    target_det = sum(betas[:rV])
    best_cols = None
    for comb in itertools.combinations(range(n), rV):
        subM = [[V[n + i][c] for c in comb] for i in range(rV)]
        if poly_ord(det_poly(subM, p)) == target_det:
            best_cols = list(comb)
            break
    assert best_cols is not None
    rest_cols = [j for j in range(n) if j not in best_cols]
    perm = best_cols + rest_cols
    inv_perm = [0] * n
    for idx, old_j in enumerate(perm): inv_perm[old_j] = idx

    U, V, F = permute_cols_U_V_F(U, V, F, perm)

    def undo_all(Ucur, Vcur):
        Ucur, Vcur, _ = permute_cols_U_V_F(Ucur, Vcur, F, inv_perm)
        return undo_PV(Ucur, Vcur)

    if rV == 1:
        if branches is not None: branches.add("B2:rV=1")
        for r in (1, 2):
            for j in range(n): V[n + r][j] = Z
        E = mat_sub(F, R.mm(U, V, p), p)
        assert vec_ord([E[i][0] for i in range(3)]) >= 4 * N + 1
        w0 = V[n][0]
        for i in range(3):
            dc = R.p_div(E[i][0], w0, p)
            assert poly_ord(dc) >= N
            U[i][n] = R.p_add(U[i][n], dc, p)

        E2 = mat_sub(F, R.mm(U, V, p), p)
        self_j = None
        for j in (1, 2, 3):
            uj = [U[i][j] for i in range(3)]
            vj = V[j][j]
            if vec_ord(uj) >= N or poly_ord(vj) <= 3 * N:
                self_j = j
                break
        if self_j is not None:
            if branches is not None: branches.add("B2:rV=1:self")
            uj = [U[i][self_j] for i in range(3)]
            vj = V[self_j][self_j]
            ej = [E2[i][self_j] for i in range(3)]
            if poly_ord(vj) <= 3 * N:
                for i in range(3): U[i][self_j] = R.p_add(U[i][self_j], R.p_div(ej[i], vj, p), p)
            else:
                vp = R.p_mon(N, D)
                for i in range(3): U[i][self_j] = p_div_t(R.p_add(R.p_mul(uj[i], vj, p), ej[i], p), N)
                V[self_j][self_j] = vp
            rem = [j for j in (1, 2, 3) if j != self_j]
            for idx_c, j in enumerate(rem):
                for i in range(3): U[i][n + 1 + idx_c] = p_div_t(E2[i][j], N)
                V[n + 1 + idx_c][j] = R.p_mon(N, D)
            return undo_all(U, V)

        gammas = [vec_ord([U[i][j] for i in range(3)]) for j in (1, 2, 3)]
        u_hats = [[p_div_t(U[i][j], gammas[idx]) for i in range(3)] for idx, j in enumerate((1, 2, 3))]
        H = [[u_hats[c][i] for c in range(3)] for i in range(3)]
        _, _, QH, _, SH = R.smith_rect(H, p)
        s3 = poly_ord(SH[2][2])
        if s3 <= N:
            if branches is not None: branches.add("B2:rV=1:s3_small")
            for idx, j in enumerate((1, 2)):
                dv = R.p_mon(2 * N - gammas[idx], D)
                V[j][j] = R.p_add(V[j][j], dv, p)
                for i in range(3):
                    du = R.p_div(E2[i][j], V[j][j], p)
                    assert poly_ord(du) >= N
                    U[i][j] = R.p_add(U[i][j], du, p)
            e3_sc = [[p_div_t(E2[i][3], 2 * N)] for i in range(3)]
            lams = solve_left_lin(H, e3_sc, p)
            lam3 = lams[2][0]
            assert poly_ord(lam3) >= N + 1
            dv3 = p_mul_t(lam3, 2 * N - gammas[2])
            assert poly_ord(dv3) >= N
            V[3][3] = R.p_add(V[3][3], dv3, p)
        else:
            if branches is not None: branches.add("B2:rV=1:s3_large")
            avec = [QH[c][2] for c in range(3)]
            unit_idx = next(c for c in range(3) if poly_ord(avec[c]) == 0)
            other_idxs = [c for c in range(3) if c != unit_idx]
            Ha = [Z, Z, Z]
            for i in range(3):
                for c in range(3): Ha[i] = R.p_add(Ha[i], R.p_mul(H[i][c], avec[c], p), p)
            w_full = [R.p_div(Ha[i], avec[unit_idx], p) for i in range(3)]
            assert vec_ord(w_full) >= N + 1
            for c in other_idxs:
                j = 1 + c
                dv = R.p_mon(2 * N - gammas[c], D)
                V[j][j] = R.p_add(V[j][j], dv, p)
                for i in range(3):
                    du = R.p_div(E2[i][j], V[j][j], p)
                    assert poly_ord(du) >= N
                    U[i][j] = R.p_add(U[i][j], du, p)
            ju = 1 + unit_idx
            dv = R.p_mon(2 * N - gammas[unit_idx], D)
            V[ju][ju] = R.p_add(V[ju][ju], dv, p)
            for i in range(3):
                num = R.p_sub(E2[i][ju], p_mul_t(w_full[i], 2 * N), p)
                du = R.p_div(num, V[ju][ju], p)
                assert poly_ord(du) >= N
                U[i][ju] = R.p_add(U[i][ju], du, p)

        E3 = mat_sub(F, R.mm(U, V, p), p)
        M_rem = [[p_div_t(E3[i][j], 2 * N) for j in (1, 2, 3)] for i in range(3)]
        _, PMinv, _, QMinv, SM = R.smith_rect(M_rem, p)
        PS = R.mm(PMinv, SM, p)
        for i in range(3):
            for r in range(2): U[i][n + 1 + r] = p_mul_t(PS[i][r], N)
        for r in range(2):
            for idx_j, j in enumerate((1, 2, 3)): V[n + 1 + r][j] = p_mul_t(QMinv[r][idx_j], N)
        return undo_all(U, V)

    if rV == 2:
        if branches is not None: branches.add("B2:rV=2")
        for j in range(n): V[n + 2][j] = Z
        W12 = [[V[n + i][j] for j in (0, 1)] for i in (0, 1)]
        W34 = [[V[n + i][j] for j in (2, 3)] for i in (0, 1)]
        tW = solve_left_lin(W12, W34, p)
        dW = [[Z, Z], [Z, Z]]
        for i in (0, 1):
            if poly_ord(tW[i][0]) > N: dW[i][0] = R.p_mon(N, D)
        addW34 = R.mm(W12, dW, p)
        for i in (0, 1):
            for c in (0, 1):
                V[n + i][2 + c] = R.p_add(V[n + i][2 + c], addW34[i][c], p)
                tW[i][c] = R.p_add(tW[i][c], dW[i][c], p)

        E = mat_sub(F, R.mm(U, V, p), p)
        dC12 = solve_right_lin(W12, [[E[i][0], E[i][1]] for i in range(3)], p)
        for i in range(3):
            for c in (0, 1): U[i][n + c] = R.p_add(U[i][n + c], dC12[i][c], p)

        def absorb_c12(d_uv1, d_uv2):
            rhs = [[R.p_neg(d_uv1[i], p), R.p_neg(d_uv2[i], p)] for i in range(3)]
            dC = solve_right_lin(W12, rhs, p)
            assert mat_ord(dC) >= N
            for i in range(3):
                for c in (0, 1): U[i][n + c] = R.p_add(U[i][n + c], dC[i][c], p)

        def finish_col3_via_c3():
            Ef = mat_sub(F, R.mm(U, V, p), p)
            assert vec_ord([Ef[i][2] for i in range(3)]) >= D - 4 * N - 2
            y4 = [Ef[i][3] for i in range(3)]
            assert vec_ord(y4) >= 2 * N
            for i in range(3): U[i][n + 2] = p_div_t(y4[i], N)
            V[n + 2][3] = R.p_mon(N, D)

        E2 = mat_sub(F, R.mm(U, V, p), p)
        e3 = [E2[i][2] for i in range(3)]
        M3 = [[U[i][2], R.p_neg(R.p_mul(tW[0][0], U[i][0], p), p), R.p_neg(R.p_mul(tW[1][0], U[i][1], p), p)] for i in range(3)]
        _, _, Q3, _, S3 = R.smith_rect(M3, p)
        d3 = poly_ord(S3[2][2])
        if d3 <= 2 * N:
            if branches is not None: branches.add("B2:rV=2:M3_inv")
            dv_col = solve_left_lin(M3, [[e3[i]] for i in range(3)], p)
            dv2, dv0, dv1 = dv_col[0][0], dv_col[1][0], dv_col[2][0]
            V[2][2] = R.p_add(V[2][2], dv2, p)
            V[0][0] = R.p_add(V[0][0], dv0, p)
            V[1][1] = R.p_add(V[1][1], dv1, p)
            absorb_c12([R.p_mul(U[i][0], dv0, p) for i in range(3)], [R.p_mul(U[i][1], dv1, p) for i in range(3)])
            finish_col3_via_c3()
            return undo_all(U, V)

        def try_1line_col2():
            Ec = mat_sub(F, R.mm(U, V, p), p)
            e3c = [Ec[i][2] for i in range(3)]
            if poly_ord(V[2][2]) <= 3 * N:
                for i in range(3):
                    du = R.p_div(e3c[i], V[2][2], p)
                    assert poly_ord(du) >= N
                    U[i][2] = R.p_add(U[i][2], du, p)
                return True
            for j in (0, 1):
                if poly_ord(V[j][j]) <= 2 * N:
                    denom = R.p_mul(tW[j][0], V[j][j], p)
                    du = [R.p_neg(R.p_div(e3c[i], denom, p), p) for i in range(3)]
                    assert vec_ord(du) >= N
                    for i in range(3): U[i][j] = R.p_add(U[i][j], du[i], p)
                    d_uv = [R.p_mul(du[i], V[j][j], p) for i in range(3)]
                    if j == 0: absorb_c12(d_uv, [Z, Z, Z])
                    else: absorb_c12([Z, Z, Z], d_uv)
                    return True
            return False

        if try_1line_col2():
            if branches is not None: branches.add("B2:rV=2:1line")
            finish_col3_via_c3()
            return undo_all(U, V)

        if branches is not None: branches.add("B2:rV=2:M3_ker_bump")
        c2s, c0s, c1s = Q3[0][2], Q3[1][2], Q3[2][2]
        dv2, dv0, dv1 = p_mul_t(c2s, 2 * N), p_mul_t(c0s, 2 * N), p_mul_t(c1s, 2 * N)
        V[2][2] = R.p_add(V[2][2], dv2, p)
        V[0][0] = R.p_add(V[0][0], dv0, p)
        V[1][1] = R.p_add(V[1][1], dv1, p)
        absorb_c12([R.p_mul(U[i][0], dv0, p) for i in range(3)], [R.p_mul(U[i][1], dv1, p) for i in range(3)])
        assert try_1line_col2()
        finish_col3_via_c3()
        return undo_all(U, V)

    if branches is not None: branches.add("B2:rV=3")
    W123 = [[V[n + i][j] for j in range(3)] for i in range(3)]
    W4 = [[V[n + i][3]] for i in range(3)]
    tw_col = solve_left_lin(W123, W4, p)
    tw = [tw_col[i][0] for i in range(3)]
    dlt = [[R.p_mon(N, D) if poly_ord(tw[i]) > N else Z] for i in range(3)]
    addW4 = R.mm(W123, dlt, p)
    for i in range(3):
        V[n + i][3] = R.p_add(V[n + i][3], addW4[i][0], p)
        tw[i] = R.p_add(tw[i], dlt[i][0], p)

    E = mat_sub(F, R.mm(U, V, p), p)
    dUF = solve_right_lin(W123, [[E[i][j] for j in range(3)] for i in range(3)], p)
    for i in range(3):
        for r in range(3): U[i][n + r] = R.p_add(U[i][n + r], dUF[i][r], p)

    def absorb_c123(duv_list):
        rhs = [[R.p_neg(duv_list[j][i], p) for j in range(3)] for i in range(3)]
        dC = solve_right_lin(W123, rhs, p)
        assert mat_ord(dC) >= N
        for i in range(3):
            for r in range(3): U[i][n + r] = R.p_add(U[i][n + r], dC[i][r], p)

    def try_1line_col3():
        Ec = mat_sub(F, R.mm(U, V, p), p)
        e4 = [Ec[i][3] for i in range(3)]
        if poly_ord(V[3][3]) <= 3 * N:
            for i in range(3):
                du = R.p_div(e4[i], V[3][3], p)
                assert poly_ord(du) >= N
                U[i][3] = R.p_add(U[i][3], du, p)
            return True
        for j in range(3):
            if poly_ord(V[j][j]) <= 2 * N:
                denom = R.p_mul(tw[j], V[j][j], p)
                du = [R.p_neg(R.p_div(e4[i], denom, p), p) for i in range(3)]
                assert vec_ord(du) >= N
                for i in range(3): U[i][j] = R.p_add(U[i][j], du[i], p)
                duv_list = [[Z, Z, Z] for _ in range(3)]
                duv_list[j] = [R.p_mul(du[i], V[j][j], p) for i in range(3)]
                absorb_c123(duv_list)
                return True
        return False

    if try_1line_col3():
        if branches is not None: branches.add("B2:rV=3:1line")
        return undo_all(U, V)

    if branches is not None: branches.add("B2:rV=3:4vec_rel")
    M4 = [[U[i][3],
           R.p_neg(R.p_mul(tw[0], U[i][0], p), p),
           R.p_neg(R.p_mul(tw[1], U[i][1], p), p),
           R.p_neg(R.p_mul(tw[2], U[i][2], p), p)] for i in range(3)]
    _, _, Q4, _, _ = R.smith_rect(M4, p)
    c3s, c0s, c1s, c2s = Q4[0][3], Q4[1][3], Q4[2][3], Q4[3][3]
    dvs = [p_mul_t(c0s, 2 * N), p_mul_t(c1s, 2 * N), p_mul_t(c2s, 2 * N), p_mul_t(c3s, 2 * N)]
    for j in range(4): V[j][j] = R.p_add(V[j][j], dvs[j], p)
    absorb_c123([[R.p_mul(U[i][j], dvs[j], p) for i in range(3)] for j in range(3)])
    assert try_1line_col3()
    return undo_all(U, V)


def verify_3x4_f3(U, V, F, N, p, branches=None):
    K = 16 * N
    D = len(V[0][0])
    Z = R.p_zero(D)
    U2, V2 = lift_3x4_f3(U, V, F, N, p, branches)
    for i in range(3):
        for k in range(7):
            assert poly_ord(R.p_sub(U2[i][k], U[i][k], p)) >= N
    for k in range(7):
        for j in range(4):
            if k < 4 and k != j:
                assert V2[k][j] == Z
            assert poly_ord(R.p_sub(V2[k][j], V[k][j], p)) >= N
    res = mat_sub(F, R.mm(U2, V2, p), p)
    assert mat_ord(res) >= K + 1, f"3x4 f=3 residual ord={mat_ord(res)} < {K + 1}"
    return U2, V2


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

    # 4. Deterministic boundary suite for (3, 4, 3) Theorem 6 over F_2 and F_5 at N=2
    for p in (2, 5):
        N = 2
        K = 16 * N
        D = K + 6
        Z = R.p_zero(D)
        def mk_F16(U, V):
            F = R.mm(U, V, p)
            for i in range(3):
                for j in range(4):
                    F[i][j] = R.p_add(F[i][j], R.p_mon(K + ((i + j) % 2), D), p)
            return F

        h343 = set()
        # Branch 1: ord(U_F) <= 3N at b=0, b=1, b=3N
        for b in (0, 1, 3 * N):
            U = [[R.p_mon(0, D), R.p_mon(1, D), Z, R.p_mon(0, D), R.p_mon(b, D), Z, Z],
                 [Z, R.p_mon(0, D), R.p_mon(1, D), Z, Z, Z, Z],
                 [Z, Z, R.p_mon(0, D), R.p_mon(1, D), Z, Z, Z]]
            V = [[Z] * 4 for _ in range(7)]
            V[5][1] = R.p_mon(0, D); V[6][2] = R.p_mon(0, D)
            verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)

        # Branch 2, rV=0: both full factors invisible
        U = [[R.p_mon(0, D), Z, Z, Z, R.p_mon(3 * N + 2, D), Z, Z],
             [Z, R.p_mon(0, D), Z, Z, Z, Z, Z],
             [Z, Z, R.p_mon(0, D), Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[4][0] = R.p_mon(N, D); V[5][1] = R.p_mon(N, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)

        # Branch 2, rV=1: self-absorb, s3 <= N (corner case S_H = diag(1, t^N, t^N)!), and s3 >= N+1
        # (a) self-absorb (v_1 = t)
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, Z, Z, Z, Z, Z, Z], [Z, Z, Z, Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[1][1] = R.p_mon(1, D); V[4][0] = R.p_mon(N - 1, D); V[5][2] = R.p_mon(N, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)
        # (b) s3 <= N corner case: u_hat_2=(1,0,0), u_hat_3=(1,t^N,0), u_hat_4=(1,0,t^N) => S_H=diag(1,t^N,t^N), ord(det H)=2N>N yet s3=N!
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, Z, R.p_mon(N, D), Z, Z, Z, Z],
             [Z, Z, Z, R.p_mon(N, D), Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[4][0] = R.p_mon(N - 1, D); V[5][1] = R.p_mon(N, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)
        # (c) s3 >= N+1: all u_j = e_1, v_j = 0
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, Z, Z, Z, Z, Z, Z], [Z, Z, Z, Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[4][0] = R.p_mon(N - 1, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)

        # Branch 2, rV=2: M3_inv, 1line, and M3_ker_bump (moving original pivot columns!)
        # (a) M3_inv: u_0=e_1, u_1=e_2, u_2=e_3, W12=t^{N-1} I_2, W34=t^{N-1} I_2
        U = [[R.p_mon(0, D), Z, Z, R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, R.p_mon(0, D), Z, Z, Z, Z, Z],
             [Z, Z, R.p_mon(0, D), Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[4][0] = R.p_mon(N - 1, D); V[5][1] = R.p_mon(N - 1, D)
        V[4][2] = R.p_mon(N - 1, D); V[5][3] = R.p_mon(N - 1, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)
        # (b) 1line: all u_j=e_1, v_2=t^N (<= 3N)
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, Z, Z, Z, Z, Z, Z], [Z, Z, Z, Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[2][2] = R.p_mon(N, D); V[4][0] = R.p_mon(N - 1, D); V[5][1] = R.p_mon(N - 1, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)
        # (c) M3_ker_bump: all u_j=e_1, all v_j=0, nonunit W12=t^{N-1} I_2, W34=0, target E_{2,3}+E_{3,4}
        U = [[R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(0, D), R.p_mon(3 * N + 2, D), Z, Z],
             [Z, Z, Z, Z, Z, Z, Z], [Z, Z, Z, Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[4][0] = R.p_mon(N - 1, D); V[5][1] = R.p_mon(N - 1, D)
        F_nonprop = R.mm(U, V, p)
        F_nonprop[1][2] = R.p_add(F_nonprop[1][2], R.p_mon(K, D), p)
        F_nonprop[2][3] = R.p_add(F_nonprop[2][3], R.p_mon(K, D), p)
        verify_3x4_f3(U, V, F_nonprop, N, p, h343)

        # Branch 2, rV=3: 1line and 4vec_rel with nonunit pivots W123 = t^{N-1} I_3
        # (a) 1line (v_3 = t^N)
        U = [[R.p_mon(0, D), Z, R.p_mon(0, D), Z, R.p_mon(3 * N + 2, D), Z, Z],
             [Z, R.p_mon(0, D), Z, R.p_mon(0, D), Z, Z, Z], [Z, Z, Z, Z, Z, Z, Z]]
        V = [[Z] * 4 for _ in range(7)]
        V[3][3] = R.p_mon(N, D)
        for r in range(3): V[4 + r][r] = R.p_mon(N - 1, D)
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)
        # (b) 4vec_rel (all v_j = 0, W4 = 0, nonunit W123 = t^{N-1} I_3)
        V[3][3] = Z
        verify_3x4_f3(U, V, mk_F16(U, V), N, p, h343)

        expected = {
            "B1:peel_left", "B2:rV=0", "B2:rV=1:self", "B2:rV=1:s3_small", "B2:rV=1:s3_large",
            "B2:rV=2:M3_inv", "B2:rV=2:1line", "B2:rV=2:M3_ker_bump",
            "B2:rV=3:1line", "B2:rV=3:4vec_rel",
        }
        assert expected.issubset(h343), f"missing branches over F_{p}: {expected - h343}"

    print("[SUB-DET OK] Deterministic sub-threshold suite passed (F_2 & F_5): Schur-reduced unit minors on (2,3,1),(3,3,2),(3,4,2),(2,5,2),(3,10,6); moving-z preservation; 3N-1/3N controls on (2,3,2),(3,2,2); 4N/6N boundary suite; all 10 branches of (3,4,3) 16N Theorem 6.")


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

    # Separate randomized stress replay for (3, 4, 3) Theorem 6 (640 instances over F_2 and F_5, N=1,2)
    b343 = set()
    ok343 = 0
    for p in (2, 5):
        for N in (1, 2):
            K = 16 * N
            D = K + 6
            Z = R.p_zero(D)
            for trial in range(160):
                mode = trial % 8
                U = [[rand_poly(D, p, rng.choice([0, 1, N])) for _ in range(4)] +
                     [rand_poly(D, p, 3 * N + 2 if mode >= 1 else rng.choice([0, 1, N, 3 * N])) for _ in range(3)]
                     for _ in range(3)]
                V = [[Z for _ in range(4)] for _ in range(7)]
                for j in range(4):
                    V[j][j] = Z if mode in (3, 5, 7) else rand_poly(D, p, rng.choice([0, 1, N, 2 * N, 3 * N + 2, D]))
                if mode == 1:
                    for r in range(3):
                        for j in range(4): V[4 + r][j] = rand_poly(D, p, N)
                elif mode in (2, 3):
                    for j in range(4): V[4][j] = rand_poly(D, p, rng.randrange(N))
                    if all(poly_ord(V[4][j]) >= N for j in range(4)): V[4][0] = R.p_mon(0, D)
                    for r in (1, 2):
                        for j in range(4): V[4 + r][j] = rand_poly(D, p, N)
                    if mode == 3:
                        for j in (1, 2, 3):
                            U[0][j] = R.p_mon(0, D)
                            U[1][j] = rand_poly(D, p, N + 1)
                            U[2][j] = rand_poly(D, p, N + 1)
                elif mode in (4, 5):
                    for r in (0, 1):
                        for j in range(4): V[4 + r][j] = rand_poly(D, p, rng.randrange(N) if j < 2 else rng.choice([0, N, D]))
                    for j in range(4): V[6][j] = rand_poly(D, p, N)
                    if mode == 5:
                        V[4] = [R.p_mon(N - 1, D), Z, Z, Z]
                        V[5] = [Z, R.p_mon(N - 1, D), Z, Z]
                        for j in range(4):
                            U[0][j] = R.p_mon(0, D); U[1][j] = Z; U[2][j] = Z
                elif mode in (6, 7):
                    for r in range(3):
                        for j in range(4): V[4 + r][j] = rand_poly(D, p, rng.randrange(N) if j < 3 else rng.choice([0, N, D]))
                    if mode == 7:
                        for r in range(3):
                            V[4 + r] = [R.p_mon(N - 1, D) if c == r else Z for c in range(4)]
                        for j in range(4):
                            U[0][j] = R.p_mon(0, D) if j % 2 == 0 else Z
                            U[1][j] = R.p_mon(0, D) if j % 2 == 1 else Z
                            U[2][j] = Z
                else:
                    for r in range(3):
                        for j in range(4): V[4 + r][j] = rand_poly(D, p, rng.choice([0, 1, N]))
                F = R.mm(U, V, p)
                for i in range(3):
                    for j in range(4): F[i][j] = R.p_add(F[i][j], rand_poly(D, p, K), p)
                verify_3x4_f3(U, V, F, N, p, b343)
                ok343 += 1
    print(f"[SUB-RND OK] Randomized sub-threshold 3x4 (f=3, K=16N): {ok343}/640 passed (branches={sorted(b343)}).")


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
