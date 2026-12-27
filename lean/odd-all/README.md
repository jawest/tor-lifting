# Every odd Type-A jet

Let `L` be the least exponent annihilating the source of the central
Tor₁ arrow and `Q` the least exponent annihilating its image. For
`xy=z^(2i+1)`, put `u=min(N,ord x,ord y)`. A formal arc exists
exactly when `Q+u<=2L`. Otherwise the last precision is `N+2L-Q`.
The orders can be read on every jet, including zero coordinates.

`UnivAll419.lean` packages the statements for the actual central
inclusion, using the left-derived extension-of-scalars comparison.
`UnivChecks419.lean` checks the length-two pair for which the Tor
exponents agree and the extra outer order is essential.

Run `bash lean/odd-all/replay.sh /path/to/pinned-lake-checkout` on
Lean 4.19.0 with Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
The replay verifies 22 reusable source hashes and 59 axiom reports.
