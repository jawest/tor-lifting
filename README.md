# tor-lifting

A few results and examples on detecting arc liftability via Tor. Given a jet over $k[t]/(t^N)$, can it be lifted to an arc over $k[[t]]$? If not, what is the largest $M$ for which it lifts modulo $t^M$? The results below answer both questions on the indicated families.

**Start here:** [Consolidated paper](paper/arc-lifting.pdf) ([LaTeX](paper/arc-lifting.tex)) · [Research roadmap](ROADMAP.md).

**New companion note:** [Exponential lifting cutoffs for three-dimensional quiver relations](paper/quiver-lifting-cutoff.pdf).

## Key results

The consolidated paper collects the earlier results. The individual notes and replays give their proofs and checks; the new three-dimensional quiver result is in a separate note.

| Family | What detects a lift, and how far it goes | Proof and checks |
| --- | --- | --- |
| **Type A, even exponent** $xy=z^{2i}$ | For every jet over any field, the middle ideal’s $\mathrm{Tor}_1$ and the capped order of its entries decide arc liftability and give the exact finite cutoff. | [Paper](paper/tor-lifting.pdf) · [Lean](lean/even/EvenComplete419.lean) |
| **Type A, odd exponent** $xy=z^{2i+1}$ | For every jet over any field, the central inclusion-induced $\mathrm{Tor}_1$ arrow and the smaller order of $x,y$ give the exact lifting profile. No separate order of $z$ is needed. On the balanced, normalized family, just the annihilator exponents of the source and image suffice. | [Paper](paper/tor-lifting.pdf) · [All-jet Lean theorem](lean/odd-all/UnivAll419.lean) · [Mathlib Tor comparison](lean/odd/SeriesActual419.lean) |
| **Split $D_4$ and split even $D_{2m}$**, characteristic ≠ 2 | The labelled periodic homology diagram and one bit recording whether the jet is centered give the exact lifting profile for every jet. In higher even type, the high-order branch uses divided arrow readings to recover a square class; one need not supply whether $x=0$ in the jet. | [$D_4$ paper](paper/split-d4.pdf) · [$D_4$ Lean](lean/split-d4/D4All.lean) · [Higher even paper](paper/split-even-d.pdf) · [Higher even Lean](lean/split-even-d/EvenComplete.lean) |
| **Odd $D_{2r+1}$**, characteristic ≠ 2 | With truncated coordinate orders supplied, the labelled diagram gives the exact lifting profile whether or not $x$ vanishes in the jet. A quadratic norm can obstruct invisible-$x$ jets, and a divided loop detects deep cancellation for visible $x$. Lean checks the comparison of all three maps with the first derived extension of scalars. | [Invisible-$x$ paper](paper/odd-d-invisible-x.pdf) · [Visible-$x$ and Tor paper](paper/odd-d-visible-tor.pdf) · [Lean replay](lean/odd-d-native/replay.sh) |
| **Determinantal jets of every rank** | The universal cokernel’s $\mathrm{Tor}_1$ gives the exact cutoff on rejection. It decides liftability for matrices with more columns than rows; for square matrices, the order of the rank-size minor ideal resolves exactly the ambiguous cases. Appending a zero column also resolves them. | [All-rank paper](paper/determinantal-all-ranks.pdf) · [Lean replay](lean/determinantal-all-ranks/replay.sh) |
| **Alternating (Pfaffian) jets**, any characteristic | Across two successive precisions, $\mathrm{Tor}_1$ of the universal cokernel decides liftability and gives the exact cutoff. One module suffices in odd size. In even size, a matching zero row and column repairs every single-module collision. | [Paper](paper/pfaffian-lifting.pdf) · [Lean replay](lean/pfaffian/replay.sh) |
| **Symmetric determinantal jets**, any characteristic | Tor at two successive precisions gives the exact lifting profile. The same two-level test applies to ordinary matrices, even when one Tor module is ambiguous. Symmetry does not reduce liftability or the last finite precision. | [Paper](paper/symmetric-lifting.pdf) · [Lean replay](lean/symmetric/replay.sh) |
| **Bounded free complexes** | An endomorphism-cohomology class determines the exact cutoff. Lifting every consecutive pair is sufficient for a simultaneous lift, even when separately chosen corrections disagree. The uniform arc horizon is $2N-1$. | [Paper](paper/complex-lifting.pdf) · [Lean replay](lean/two-step/replay.sh) |
| **Rank-bounded complexes** | Test adjacent products and individual minors independently. The smaller cutoff controls joint lifting, and the dimension inequalities determine which exact generic ranks can be prescribed. | [Paper](paper/rank-complexes.pdf) · [Lean replay](lean/rank-complexes/replay.sh) |
| **Square-zero quiver jets**, including loops | Stack all paths through each vertex before testing; separate paths can give false positives. The vertex obstructions and arrow minors give the sharp cutoff; aggregate rank budgets also decide which exact generic ranks an arc can realize. | [Paper](paper/quiver-lifting.pdf) · [Lean replay](lean/quiver-lifting/replay.sh) |
| **Selected quiver relations, two-dimensional center** | Complete-bipartite components reduce to the square-zero test. A missing corner raises the sharp worst-case horizon from $2N-1$ to $3N-2$ for the three-relation problem. For a two-dimensional center, a bottleneck-path formula gives the exact cutoff for every relation graph. | [Consolidated paper](paper/arc-lifting.pdf) · [Lean replay](lean/quiver-lifting/replay.sh) |
| **Selected quiver relations, three-dimensional center** | An explicit graph with $18s+16$ relations has sharp deciding precision $2^s(N-1)+1$ on a primitive frame chart over any field. The 52-relation example lifts through $4N-4$ and fails at the next precision. Unlike in dimension two, no cutoff depending only on $N$ works across all relation graphs. | [Note](paper/quiver-lifting-cutoff.pdf) · [LaTeX](paper/quiver-lifting-cutoff.tex) · [Edge list](checks/quiver-two-round-edges.csv) · [Lean](lean/quiver-incidence/QuiverIncidence419.lean) |

## Why the maps matter

- In odd Type A, two jets can have isomorphic individual periodic complexes for **every** standard rank-one ideal, yet only one lifts to an arc. The central inclusion distinguishes them. See the [all-ideal comparison](lean/odd/SeriesAll419.lean) and [finite cutoff](lean/odd/SeriesLift419.lean).
- The natural asymmetric test using only the source is valid under a strict target bound but fails at the boundary, already for a length-three jet. The [repaired criterion](lean/asymmetric/AsymFinal419.lean) tests the endpoint with the larger pivot first.
- On split $D_6$, a directed triangle retains a square class that some two-arrow subdiagrams lose. This comparison is proved in the [main paper](paper/tor-lifting.pdf) and tested by [finite-field controls](checks/d6-patterns.py), rather than covered by the Lean replay.

## Formalization scope

The Type-A results compute actual Mathlib $\mathrm{Tor}_1$ invariants. The Type-D detectors are computed using the first homology of explicit periodic complexes. In odd Type D, the [natural comparison](lean/odd-d-native/NDDiagram.lean) identifies both endpoints and all three labelled maps with Mathlib’s first left-derived extension of scalars. For split $D_4$, the [endpoint comparison](lean/split-d4/D4Derived.lean) identifies the three endpoints with Mathlib’s first left-derived extension of scalars in the invisible-$x$, short-product case; it does not identify the full arrow diagram. The all-rank determinantal Lean replay checks the actual universal cokernel subject to syzygy exactness and a transported Smith frame; those inputs are justified on paper. The complex replay checks the two-step and bounded-complex obstructions, including the shared-arrow gluing lemma. The homological quotient is checked in coordinates; no bundled derived-category comparison is claimed. The symmetric two-level replay checks the geometric lifting comparison under supplied ordinary Smith data and two transported frames; universal syzygy exactness is proved on paper. The Pfaffian replay also assumes syzygy exactness and a transported alternating congruence frame, proved in its companion. The [earlier companion](paper/determinantal-lifting.pdf) treats rank one and the determinant hypersurface separately.

The [three-dimensional quiver companion](paper/quiver-lifting-cutoff.pdf) computes an exact cutoff on the displayed frame chart, not a global cutoff for each individual graph. Its [Lean file](lean/quiver-incidence/QuiverIncidence419.lean) checks the normalized incidence reduction over a commutative ring. The moving-frame and valuation proofs are in the note. The explicit small graph allows labels to coincide in the closed fiber; the note credits [Lee and Vakil's incidence universality](https://arxiv.org/abs/1202.3934) for the qualitative comparison with distinct configurations.

Start with [*Detecting Arc Liftability by Tor*](paper/tor-lifting.pdf) ([LaTeX](paper/tor-lifting.tex)). See also the [prior-art comparison](paper/literature-review.md) and [references and reading guide](references/README.md).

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
bash lean/odd-d-native/replay.sh /path/to/pinned-lake-checkout
bash lean/determinantal/replay.sh /path/to/pinned-lake-checkout
bash lean/determinantal-all-ranks/replay.sh /path/to/pinned-lake-checkout
python3 checks/determinantal-square-collisions.py
bash lean/pfaffian/replay.sh /path/to/pinned-lake-checkout
bash lean/symmetric/replay.sh /path/to/pinned-lake-checkout
bash lean/two-step/replay.sh /path/to/pinned-lake-checkout
python3 checks/even-d-square.py
python3 checks/d4-dispatch.py
python3 checks/d6-patterns.py
python3 checks/odd-all-f2.py
python3 checks/wide-raw.py
```

For the three-dimensional companion, run `node checks/quiver-incidence-replay.js` from this repository to replay all 96 cases. From the pinned Lake checkout, run `lake env lean /absolute/path/to/tor-lifting/lean/quiver-incidence/QuiverIncidence419.lean` to check the normalized reduction and print its axiom audit.

The replay uses a temporary output directory. It preserves the toolchain pin and checks the named axiom reports against the expected results. Numeric controls are independent tests, not substitutes for the formal proof.

This is work in progress. The Type-A results concern pointwise formal and finite liftability; they do not classify components of jet schemes or establish publication priority. The manuscript is a reviewed, condensed revision of a Gemini-assisted draft.
