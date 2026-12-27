# Asymmetric Type A: the larger endpoint repairs the test

The vanishing threshold of the central image can miss an obstruction when the
target pivot equals the smaller outer order. Testing fullness at the larger
endpoint repairs the criterion, and a strict target-pivot bound is enough to
recover the original source-and-image test. The criterion computes the last
finite lifting precision in both obstructed branches.

- `AsymTor419.lean`: comparison to the inclusion-induced Mathlib Tor map.
- `AsymFinal419.lean` and `AsymFinite419.lean`: exact arc and finite criteria.
- `AsymBoundary419.lean` and `AsymChecks419.lean`: length-three and asymmetric controls.

Run `bash lean/asymmetric/replay.sh /path/to/pinned-lake-checkout`, with
Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
Eleven shared source hashes and 85 standard-only axiom reports are checked.
