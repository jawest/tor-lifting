# Review README: Coupled Sparse $m \times n$ Matrix-Product Threshold

Branch: `review/coupled-sparse-mxn-threshold` (kept strictly separate from `main` and the consolidated paper).

## 1. Established All-Field Theorem (`paper/coupled-sparse-c0c1ff.tex`)

Let $k$ be **any field** (arbitrary characteristic, including $\mathrm{char}\,k = 2$), $R = k[[t]]$, $m \ge 2$, $n \ge 1$, and $f \ge 0$. Consider the patterned $m \times n$ matrix-product system $U V = F(z)$ with one private channel per output column ($\mathrm{C}_1, \dots, \mathrm{C}_n$) and $f$ full channels ($\mathrm{Full}_1, \dots, \mathrm{Full}_f$):
$$U = (u_1 \mid \dots \mid u_n \mid U_F) \in M_{m \times (n + f)}(R), \qquad V = \begin{pmatrix} \mathrm{diag}(v_1, \dots, v_n) \\ V_F \end{pmatrix} \in M_{(n + f) \times n}(R).$$

- **Sharp $2N$ full-channel threshold ($f = m + n - 2$):**
  1. **Sufficiency (Theorem 2, $f \ge m + n - 2$, $N \ge 1$):** Every length-$N$ jet $(U, V, z)$ that lifts modulo $t^{2N}$ lifts to an exact arc over $R$ (holding $z$ fixed), across all unit and nonunit pivot profiles. Proved via the Column-Submodule Smith-Cap Lemma (Lemma 1) applied on the saturated left kernel of the finalized soft columns.
  2. **Necessity (Proposition 3, $0 \le f \le m + n - 3$, $N \ge 2$):** Including $m = 2, n = 1, f = 0$ (empty $V_0$), matching clogging gives a length-$N$ jet on $U V = z^{2N} E_{m, 1}$ ($z \equiv t \pmod{t^N}$) whose exact last successful lifting precision is $2N$, **even when $z$ is allowed to move** (since $z = t + t^N h$ with $N \ge 2$ satisfies $z^{2N} \equiv t^{2N} \pmod{t^{3N - 1}}$, preserving the leading term modulo $t^{2N + 1}$).
- **Both preservation conditions (verified in every proof and replay):**
  1. **Pattern preservation:** All $n(n - 1)$ off-diagonal entries in the top $n \times n$ block of $V$ remain identically $0$ over $R$.
  2. **Jet preservation:** The exact arc $(U', V', z')$ agrees with the input jet modulo $t^N$, i.e. $U' \equiv U \pmod{t^N}$, $V' \equiv V \pmod{t^N}$, and $z' = z$ (fixed $z$ on sufficiency; $z' \equiv z \pmod{t^N}$ allowed on necessity).
- **Scope note:** $f = m + n - 2$ is a threshold on the number of *full* channels within this patterned family, not a saving in total channels or variables over dense $w = m + n - 1$. (When $m = 1$, $f = 0$ already suffices.)

## 2. Separate Sub-Threshold Classification (`paper/coupled-sparse-subthreshold.tex`)

Kept strictly separate from the established $2N$-threshold supplement:
- **Complete $m = 2$ dichotomy (every field $k$):**
  - $\lceil n / 2 \rceil \le f \le n - 1$ (including $m = 2, n = 3, f = 2$ and $m = 2, n = 4, f = 2$): uniform **$4N$** arc lifting holds across all polynomial targets (holding $z$ fixed), while matching clogging on $z^{3N - 1} E_{2, 1}$ ($N \ge 2$) gives exact last precision **$3N - 1$** even with moving $z$.
  - $0 \le f \le \lfloor (n - 1) / 2 \rfloor$ (including $m = 2, n = 3, f = 1$): **no uniform bound exists** — a fixed $0/1$ jet fails on $z^M E_{2, 1}$ at exact last precision $M$ for every $M \ge 2N$, even with moving $z$.
- **First sub-threshold width $f = m + n - 3$ ($n \ge 2$):** Uniform linear bound holds everywhere ($4N$ for $m = 2$, $6N$ for $m \ge 3$, holding $z$ fixed; an independent proof sharpens $m = 2, f = n - 1$ to $3N$ and $f = m + n - 3$ in higher dimensions to $3N + b$).
- **General arbitrarily delayed failure criterion (Schur-Reduced Column-Intersection):** Covers both the $f \le m - 2$ control and every $(m, n, f)$ with $a \in \{0, \dots, \min(f, m - 2)\}$ satisfying $(n - 1)(m - a - 1) \ge (m - a)(f - a)$ (smallest examples in $m - 1 \le f \le m + n - 3$: $(2, 3, 1)$, $(3, 3, 2)$, $(3, 4, 2)$, and $(3, 10, 6)$ where $a = 0$ beats $a = m - 2$).
- **Deficit-2 resolution for $(m, n, f) = (3, 4, 3)$ (Theorem 6):** Uniform **$16N$** arc lifting holds across all polynomial targets with $z$ fixed, over every field $k$ (including $\mathrm{char}\,k = 2$). Peeling handles $\mathrm{ord}(U_F) \le 3N$ via the $2 \times 4, f' = 2$ theorem at precision $N + b \le 4N$; for $\mathrm{ord}(U_F) > 3N$, all four visible right ranks $r_V \in \{0, 1, 2, 3\}$ of $V_F$ close constructively by Laplace-minor peeling and private-channel kernel bumps. Next open deficit-2 triples: $(3, 5, 4)$ and $(4, 4, 4)$.

## 3. Exact Verification Commands

All computational checks are separated into deterministic boundary suites and randomized stress replays (over $\mathbb{F}_2$ and odd characteristics):

```bash
# Established f = m + n - 2 supplement: deterministic boundary suite only
python3 checks/replay_five_vs_seven.py --deterministic

# Established f = m + n - 2 supplement: separate randomized stress replay (2,880 instances)
python3 checks/replay_five_vs_seven.py --randomized

# Full replay (Part A + Part B1 + Part B2)
python3 checks/replay_five_vs_seven.py

# Separate sub-threshold note (incl. (3,4,3)): deterministic suite only
python3 checks/coupled-sparse-subthreshold.py --deterministic

# Separate sub-threshold note (incl. (3,4,3)): separate randomized stress replay (2,880 instances)
python3 checks/coupled-sparse-subthreshold.py --randomized
```

## 4. PDF Build Note

No TeX engine (`pdflatex`, `xelatex`, `lualatex`, `tectonic`, `latexmk`) is installed in the generating sandbox, so compiled PDFs were not produced in this environment. Both LaTeX sources (`paper/coupled-sparse-c0c1ff.tex` and `paper/coupled-sparse-subthreshold.tex`) passed pure-ASCII static LaTeX linting (0 errors, balanced braces/environments/math, all cross-references resolved) and compile directly with:

```bash
pdflatex -interaction=nonstopmode paper/coupled-sparse-c0c1ff.tex
pdflatex -interaction=nonstopmode paper/coupled-sparse-subthreshold.tex
```
