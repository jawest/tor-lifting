# One middle ideal detects every jet for even exponents

On `xy=z^(2i)` take the middle ideal `(x,z^i)`. The capped minimum
entry order `p` and the least exponent `e` annihilating its actual
Mathlib Tor₁ determine the lifting profile: a formal arc exists if
and only if `e=p`; otherwise the last precision is `N+e`.
No balance or visibility assumption is needed.

- `EvenComplete419.recover` proves the criterion and the representative-independent determinant margin.
- `EvenJetLift419.exact_cutoff` checks the actual reduction maps between truncated jet rings.
- `EvenPresentation419.need_content` shows that the capped content cannot be dropped.
- `EvenStress419` contains strict middle-pivot and zero-matrix tests.
- `check-all.py` independently checks 14,225 finite precision questions over two fields.

Run `bash lean/even/replay-all.sh /path/to/pinned-lake-checkout` from the
repository root with Lean 4.19.0 and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The replay compiles in a temporary directory; it reuses pinned Mathlib,
not project oleans, and verifies the checksums of shared Lean sources.
