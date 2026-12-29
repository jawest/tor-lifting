# Exact `4N - 2` Repairs and Off-Diagonal Mixed-`(2, 1, 2, 3)` Lifting for §14

Branch: `review/sparse-global-4n-minus-two` (based on `1644a9c6ae9ff71c8cddb3182cf3f3566f3ec25a`; updated on top of `a36a7e1`).
Files on the review branch (`main`, `paper/arc-lifting.tex`, and `paper/arc-lifting.pdf` untouched):

- `paper/sparse-global-4n-minus-two.tex` — self-contained proofs of Lemma 1.1 (common `4N - 2` reduction), Theorem 1 (`r_1 >= 1`), Lemma 3.1 + Theorem 2 (corrected free `R`-module splitting `free = F_low (+) F_ker` at scales `t^(2N-1)` and `t^(2N-2)`), **Theorem 3** (uniform off-diagonal `(P, Delta X_{1,1}, Q_2)` repairs in the missing mixed `(2,1,2,3)` chart for arbitrary series, including the unconditional `N >= 4` four-corner repair for invisible `U_2`, unit `p_2`, invisible `u_3`, and `nu(D_{1,2}) <= nu(b_1 - b_2 D_{1,1})`), and §5 controls + coincident-line compatibility system.
- `checks/SparseGlobal4NMinusTwo.py` — exact untruncated rational-function replay over `F_2, F_3, F_4, F_5` with an independent dense-convolution product verifier clearing all denominators.

## What Changed in This Pass

1. **Fixed §3 (`free = F_low (+) F_ker`):** Removed the invalid claim that the congruence submodule `F_N` has a complementary `R`-summand. Constructed the genuine free `R`-module direct sum `free = F_low (+) F_ker` via mod-`t` unit-pivot elimination on the `Y_r` (`0 < h_r < N`) rows, proved `t^(2N-2) F_N = t^(2N-1) F_low + t^(2N-2) F_ker`, and verified in Lemma 3.1 that all pivot rows vanish identically and all valuations hold across Theorem 2 without extra hypotheses.
2. **Proved Theorem 3 (Uniform `4N - 2` off-diagonal repairs in missing mixed `(2,1,2,3)`):**
   - **Part (A):** Pure Row-2 `Q_2`-repair (all `U_2`, even coincident, all `alpha, p_i`, all fields incl. `F_2`, all `N >= 2`) whenever `nu(beta_0) <= min(3N - 2 + nu(b_1_tilde) - nu(D_{1,2}), nu(gamma_3) + 3N - 2 - nu(v_3))`.
   - **Part (B):** Top-row `P`-de-tightening for invisible `U_2`, unit `p_2`, `nu(alpha) >= 1` (all fields incl. `F_2`, all `1 <= r <= N - 1`, all `N >= 2`, arbitrary `b_i, u_3, p_3`).
   - **Part (C):** Simultaneous `P`-de-tightening for `nu(alpha) = 0`, invisible `U_2, U_3`, unit `p_2, p_3` (including `L = 2N - 3` over `F_2` when `nu(v_3) = 2N - 2` and `nu(D_{1,2}) - nu(D_{1,1}) <= N - 3`, requiring `N >= 3`).
   - **Part (D):** Coupled `(Delta X_{1,1}, P)`-de-tightening for `nu(alpha) = 0`, slack label `3` (`nu(v_3) <= 2N - 2`), `nu(gamma_3) <= min(N - 2, N - 2 + nu(b_1_tilde) - nu(D_{1,2}))`, and `nu(beta_0) >= nu(gamma_3) + 1`.
   - **Part (E) (`N >= 4` unconditional):** For `N >= 4`, invisible `U_2`, unit `p_2`, completely invisible `u_3 in t^N R^3`, and `nu(D_{1,2}) <= nu(b_1_tilde)` (all primitive-`D_{1,2}` cases for arbitrary `b_0, b_1, b_2, b_3 in R`), Step 0 (`nu(v'_3) <= N`) + Parts (A), (D) + the four-corner identity `A_{1,1} - A_{1,0} - A_{0,1} + A_{0,0} = p_2 t^(2N+1)` give an unconditional `4N - 2` lift over every field including `F_2`. Uses `N >= 3` for `nu(Q_2) >= 2N - 3 >= N` and `N >= 4` for `nu(Q_2(gamma_3 + Delta b_3)) >= 3N - 4 >= 2N = N + nu(v'_3)`, excluding the sharp `N = 2` witness.
3. **Isolated the coincident-line compatibility system (§5):** Recorded the exact two-equation homogeneous system blocking pure `(P, H, v_2, v_3)` de-tightening when `f_2 != f_3`, together with an explicit `F_2` control at `N = 4` showing that moving `Q_2 = t^4` still lifts it identically.

## Exact Replay Command

```bash
python3 checks/SparseGlobal4NMinusTwo.py
```
