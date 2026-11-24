# Curved-chart transfer of one-time owner incidence charge (2026-09-27)

Status: the minimal transfer interface is proved in
`N2CurvedChartOwnerIncidenceTransfer20260927.lean`; focused Lean and axiom
checks passed. No general curved NSR-S chart has yet discharged its
Jacobian/multiplicity domination premise.

The existing `N2AffineDiskOneTimeIncidenceCharge20260927` already proves the
same-allocation, no-extra-quantitative-premise rank-one Gaussian charge for
the actual affine canonical disks. Reinstantiating the new common-frame
theorem there would only duplicate that result. The next useful atom is the
measure-distortion interface for a curved chart.

Let `χ : Ω → A × T` be a measurable physical coordinate map, with actual
prior `μ` on `Ω`. A chart Jacobian/area argument should prove the concrete
measure inequality

`Measure.map χ μ ≤ M • (normal.prod tangent)`

for some finite `M ≥ 0`, on the chart region under consideration. This one
inequality includes both inverse Jacobian distortion and chart multiplicity;
neither is silently inferred from intrinsic `G_q`. If the chart is only local,
replace `μ` by its restriction to that physical chart. The reference normal
measure has a verified `D r^q` ball bound and the reference tangent measure
is tight. The source sets and owner-incidence sets in the chart retain the
same least-index allocation; no canonical cell is replaced by a new one.

Lean atom: apply the common-frame one-time charge to the coordinate
incidence union `J_N(r)`, then use the pushforward measure domination to
bound `μ.real (χ ⁻¹' J_N(r)) ≤ M · (normal.prod tangent).real J_N(r)`.
Choosing the reference bound at accuracy `η/(M+1)` gives an actual physical
charge at accuracy `η`, with one finite head and head-dependent cutoff.

No common frame, Jacobian bound, multiplicity bound, or canonical-cell
coordinate identification follows from clean compatibility or finite
`G_q` alone. These remain caller proofs for a genuinely curved NSR-S model.
The file separately proves that the coordinate incidence union is measurable
from measurable sources; no measurability assumption on the raw zero traces
is needed because their metric thickenings are open.
