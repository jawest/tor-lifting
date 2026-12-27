# Odd Type A: the inclusion contains extra information

For odd (m), there is a family of pairs of jets on (xy=z^m) whose individual
periodic models for ((x,z^j)) agree at every index (j), while the central
inclusion-induced Tor maps distinguish their lifting outcomes.

* `SeriesAll419.lean`: alternating isomorphisms for the individual periodic models.
* `SeriesActual419.lean`: the actual Mathlib Tor comparison and obstruction to identifying the maps by two endpoint isomorphisms.
* `SeriesLift419.lean`: polynomial arc and sharp finite extension cutoff.
* `SeriesControl419.lean`: unequal-order family and sign regression in characteristic three.

Run `bash lean/odd/replay.sh /path/to/pinned-lake-checkout` from the repository root, with
Lean 4.19.0 and the pinned Mathlib cache. The replay checks the hashes of its ten
shared inputs in `lean/`, then builds and audits this slice in isolation.
