# Exact `4N - 2` Repairs and Residual Boundary Controls for §14 (`(3, 4, 3)` Sparse Factorization)

Branch: `review/sparse-global-4n-minus-two` (based on `1644a9c6ae9ff71c8cddb3182cf3f3566f3ec25a`).
Files added for review (leaving `main`, `paper/arc-lifting.tex`, and `paper/arc-lifting.pdf` untouched):

- `paper/sparse-global-4n-minus-two.tex` — self-contained proofs of the common `4N - 2` reduction, Theorem 1 (`r_1 >= 1`), Theorem 2 (`r_1 = 0` coupled active-parallel repair), and the three boundary controls + missing lemma.
- `checks/SparseGlobal4NMinusTwo.py` — exact untruncated rational-function replay over `F_2, F_3, F_4, F_5` with an independent dense-convolution product verifier clearing all denominators.

## Exact Coverage Table (Precision `M = 4N - 2`, Preserving All Factors `mod t^N` and Fixed `G`)

Given `X` with one visible Smith pivot `a <= N - 1` (Smith form `X = diag(t^a, H)`), lower `2 x 4` input block `D` with Smith orders `(r_1, r_2)`:

| Regime / Pivot Orders | Fields Covered | Lengths | Result & Mechanism |
| --- | --- | --- | --- |
| `a <= N - 2`, or all `nu(p_i) >= 1` | All fields | `N >= 2` | Existing §14 bound (`J = N + s <= 2N - 2`) |
| `a = N - 1`, `nu(H) <= 2N - 2` | All fields | `N >= 2` | Weak-row repair (`d <= 3N - 2`) |
| **`a = N - 1`, `r_1 >= 1` (`D == 0 mod t`)** (all two-visible-order charts `1 <= r_1 <= r_2 <= N - 1`, plus `0` or `1` visible lower orders with `r_1 >= 1`) | **All fields (incl. `F_2`)** | **`N >= 2`** | **Theorem 1** (uniform `L_A` has `h_1, h_2 <= N - 1`, weight-zero active zeroing + `t^(-1)` scale-down for `h_j = 0`, cutoff-`2N` elimination) |
| **`a = N - 1`, `r_1 = 0`, slack (`T = empty`)** | **All fields (incl. `F_2`)** | **`N >= 2`** | **Theorem 2(1)** (`Lambda_act` vacuous; includes de-tightened invisible `U_k` with `nu(p_k) >= 1`) |
| **`a = N - 1`, `r_1 = 0`, `(3,1,1,2)`** with visible `U_k` not parallel to gap `U_{i_0}` | **All fields (incl. `F_2`)** | **`N >= 2`** | **Theorem 2(2)** (exact `R`-lifted active-parallel move, `Delta U_k = 0` even at `c_k = N - 1`) |
| **`a = N - 1`, `(0, r_2)` with `1 <= r_2 <= N - 1`** | `(1,1,2,4)`: **all fields**; `(2,2,2,4)`: **`|k| >= 3`** (and `F_2` outside parallel distinct `Y_2` lines, or with transverse `U_k`); `(2,1,2,3)`: **all fields** if `im(free -> Y_2) not subset ker pi_{i_0}` or transverse `U_k` | **`N >= 2`** | **Theorem 2(3)** (`h_2 <= N - r_2 <= N - 1`) |
| **`a = N - 1`, `(0, 0)`** (`h_1 = h_2 = N`, visible `T`) | `(2,2,2,4)` (`|T|=2`): **`|k| >= 3`** if each gap transverse to some `U_{k_s}`; **`F_2`** if some gap transverse to both or gaps transverse to distinct `U_{k_s}`. `(2,1,2,3)`: **all fields** if `Lambda_act` surjective mod `t` and `ker(Lambda_act) not subset ker pi_{i_0}^2` | **`N >= 2`** | **Theorem 2(4)** |
| Remaining boundary: `a = N - 1`, `r_1 = 0`, tight active labels all coincident with gap or invisible with `nu(p_k) = 0` (plus `F_2` parallel-line collision / rank-drop `Lambda_act`) | Open for general `N >= 4` (genuinely fails at `N = 2`, `H_k(2) = 7`) | `N >= 4` | Controls A, B, C show failure of Coupled Move I is not nonlifting; requires a uniform `(P, Q, Delta X_{1,1}, v_k)` de-tightening lemma using `N >= 4` |

## Reproducible Exact Replay Command

```bash
python3 checks/SparseGlobal4NMinusTwo.py
```

Verified on `F_2, F_3, F_4, F_5` across `N = 2, 4, 5`:
- Theorem 1: 216 exact polynomial lifts (deterministic Corner A, all 4 residual tuples, `h_2 = 0` zeroing + scale-down, and 144 randomized stress tests), 0 failures.
- Theorem 2: 94 deterministic exact polynomial lifts across all four tuples including `c_k = N - 1` over `F_2`, 0 failures.
- Controls A, B, C: exact failure checks for Coupled Move I paired with explicit exact polynomial arc lifts verified by independent dense convolution.
