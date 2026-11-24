# N1 literal strict-IFT source versus transported source: pointwise overlap

`N1PeriodicSelectedTransportOverlap20260927.lean` proves
`selected_source_transport_has_pointwise_overlap` for the actual periodic
canonical chart. Fix any physical base point. There is a positive radius `r`
whose ball remains inside the transported **literal base** `Classical.choose`
source at every integer two-shift. At each translated centre `k`, a possibly
smaller positive radius `ρₖ ≤ r` lies in the intersection of that transported
base source with the **literal independently chosen** source at `k`.

`selected_source_uniform_radius_iff_uniform_transport_overlap` identifies the
remaining quantitative gate exactly: the literal chosen sources have a
common orbit radius if and only if these overlaps have a common orbit radius.
This avoids requiring full translated-source inclusion, which is stronger
than needed.

Verification: from the repository root, run
`lake env lean Research/NoiseSelectedRectification/N1PeriodicSelectedTransportOverlap20260927.lean`.
The command succeeds, and `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`.

The proof uses the actual selected source's pointwise open-neighborhood
certificate and the exact two-shift ball identity. It does **not** prove a
uniform lower bound for `ρₖ`, selected-source translation inclusion, or a
complete original reciprocal-grid certificate along the infinite orbit.
The independent witness-selection counterexample in
`N1PeriodicStrictIFTWitnessSelectionBoundary20260927.lean` shows why the
open/approximation contract alone cannot yield such a bound. The original
N1 global strip obligation therefore remains open.
