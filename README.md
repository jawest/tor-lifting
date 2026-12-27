# tor-lifting

**When does a jet on $xy=z^m$ lift to a formal arc, and what can Tor see?** This project gives criteria, exact lifting cutoffs, and counterexamples on Type-A, Type-D, and determinantal varieties. Lean checks the calculations and the stated lifting results.

For a prescribed inclusion of rank-one ideals, the source of the induced $\operatorname{Tor}_1$ map and the image of that map each have a least annihilating power of $t$. On the stated balanced, normalized family, their two exponents detect a formal arc and give the exact maximum finite lifting precision when no arc exists. The result holds over any field. The note explains the calculation and gives examples in which either test on its own fails.

For odd $m$, the individual periodic complexes of all the standard ideals can agree for two jets while the central inclusion-induced Tor map distinguishes their lifting outcomes. The [odd Type-A theorem](lean/odd/SeriesActual419.lean) computes the actual Mathlib Tor exponents. The all-ideal comparison and precise lifting cutoff are in [SeriesAll419](lean/odd/SeriesAll419.lean) and [SeriesLift419](lean/odd/SeriesLift419.lean).

For even $m=2i$, the middle ideal’s Tor group and capped entry order give the [exact lifting profile](lean/even/EvenComplete419.lean). For odd $m=2i+1$, the central Tor arrow and smaller outer-coordinate order give an [all-jet criterion](lean/odd-all/UnivAll419.lean) without separately measuring the order of $z$. Both hold over any field, with no balance or visibility assumption.

The repaired asymmetric criterion tests the endpoint with the larger pivot first. The source-only rule is valid under a strict target bound; at the boundary a smaller counterexample already occurs at length three. See [the formal and finite criteria](lean/asymmetric/AsymFinal419.lean).

For split $D_4$, an [all-jet detector](lean/split-d4/D4All.lean) uses the periodic homology diagram and one centering bit to determine arc liftability and the exact finite cutoff. The [companion note](paper/split-d4.pdf) gives the rule and a sharp example showing why the bit is needed. The three endpoints agree with Mathlib’s first left-derived extension of scalars in the [invisible-$x$, short-product sector](lean/split-d4/D4Derived.lean); the full six-arrow comparison is separate.

For every split $D_{2m}$ with $m\ge3$ in characteristic different from two, the [all-jet detector](lean/split-even-d/EvenComplete.lean) gives formal liftability and the exact last finite precision without an $x$-visibility flag. The [companion note](paper/split-even-d.pdf) gives the two-branch rule and a signed $D_8$ example in characteristic three. This is a periodic-homology comparison, not a bundled Mathlib Tor identification.

For split $D_6$, the original paper shows how a directed triangle retains the square class lost by some two-arrow subdiagrams. This is a paper proof with [finite-field controls](checks/d6-patterns.py), not yet part of the Lean replay.

For odd $D_{2r+1}$, the [invisible-$x$ detector](lean/odd-d/EdgeAll.lean) covers every jet with supplied $y,z$ orders. The [companion note](paper/odd-d-invisible-x.pdf) explains the divided maps, the exact cutoff, and the rational example where the obstruction is a quadratic norm rather than a square. This is checked periodic homology, not a bundled Mathlib Tor identification.

For [determinantal jets](paper/determinantal-lifting.pdf), the first derived scalar extension of the universal cokernel determines the exact finite cutoff on rejection. On the determinant hypersurface, adding the submaximal-minor ideal decides whether there is an arc. The [Lean replay](lean/determinantal/replay.sh) checks the determinant hypersurface and the rank-at-most-one $2\times3$ case, given a Smith presentation. The companion also gives a paper proof for larger rank-one matrices.

- Companion proof draft: [PDF](paper/tor-lifting.pdf) · [LaTeX source](paper/tor-lifting.tex)
- [Reviewed prior-art comparison](paper/literature-review.md)
- [Reference sources, reading guide, and local download helper](references/README.md)
- [Formal arc criterion](lean/AToricPlateauFormal419.lean)
- [Exact finite-precision profile](lean/AToricWideFinite419.lean), theorem `exact_tor_precision_profile`
- [Signed numerical controls](checks/wide-raw.py)

## Replay

Use Lean **4.19.0** and a populated Lake checkout with Mathlib at **c44e0c8ee63ca166450922a373c7409c5d26b00b** (the pin used by the parent geometric Langlands project). Then:

```sh
bash lean/replay.sh /path/to/pinned-lake-checkout
bash lean/odd/replay.sh /path/to/pinned-lake-checkout
bash lean/even/replay-all.sh /path/to/pinned-lake-checkout
bash lean/asymmetric/replay.sh /path/to/pinned-lake-checkout
bash lean/odd-all/replay.sh /path/to/pinned-lake-checkout
bash lean/split-d4/replay.sh /path/to/pinned-lake-checkout
bash lean/split-even-d/replay.sh /path/to/pinned-lake-checkout
bash lean/odd-d/replay.sh /path/to/pinned-lake-checkout
python3 checks/odd-d-edge.py
bash lean/determinantal/replay.sh /path/to/pinned-lake-checkout
python3 checks/even-d-square.py
python3 checks/d4-dispatch.py
python3 checks/d6-patterns.py
python3 checks/odd-all-f2.py
python3 checks/wide-raw.py
```

The replay uses a temporary output directory. It preserves the toolchain pin and checks the named axiom reports against the expected results. Numeric controls are independent tests, not substitutes for the formal proof.

This is work in progress. The Type-A results concern pointwise formal and finite liftability; they do not classify components of jet schemes or establish publication priority. The manuscript is a reviewed, condensed revision of a Gemini-assisted draft.
