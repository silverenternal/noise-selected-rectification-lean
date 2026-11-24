# G2 conditional fixed-domain majorant blueprint

## Scope and quantifiers

The generic **physical pointwise-envelope instantiation route is retired**
as of 2026-09-13. `P2GaussianPhysicalEnvelopeObstruction.lean` proves that
the normalized ordinary quadratic Gaussian cannot satisfy this interface on
a physical cell containing a one-sided neighbourhood of its peak. The
conditional schema and its proofs below remain valid. The viable target is
a physical cell-integral budget or an envelope after normal rescaling; see
`G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`.

This is a conditional analytic schema. Cells and envelopes are still supplied
in `Spec`; no prescribed geometric comparator or NSR-S instance has been
constructed. Its chart, ownership, Jacobian, prior and physical likelihood
formula must still be derived from F-side data before the G1/G2 gates can pass.

Take `g : ℝ → X → ℝ≥0∞`, a noise scale `s`, and indexed cell budgets `M_i`.
The schema has one positive `epsilonMax`, common measurable disjoint cells
whose union equals `S`, and one family of measurable envelopes `e_i` independent
of noise. For every `0 < ε < epsilonMax`:

- `s ε` is finite and strictly positive;
- `g ε` is a.e. measurable on each cell;
- the normalized integrand `g ε / s ε` is a.e. bounded by `e_i`;
- the explicit cell estimate `∫_{C_i} g ε ≤ s ε * M_i` holds.

The envelope total is finite: `∑' i, ∫_{C_i} e_i ≠ ∞`. ENNReal `Summable`
alone is automatic, even for infinite total mass, and must not encode this.
`M_i` is an indexed cell budget; finiteness of an owner budget does not allow
using its full mass once for every one of infinitely many child cells.

## Implemented consequences

`allocatedMass_tsum_ne_top` exports genuine total finiteness. Restriction
monotonicity transfers both normalized a.e. domination and the raw cell bound.
The generic restriction results give finite ENNReal total and a summable real
series after `toReal`, with no missing comparison lemma.

For uniform tails, let an arbitrary parameter choose one subset per common
cell and one integrand a.e. dominated by its envelope. By
`ENNReal.tendsto_tsum_compl_atTop_zero`, first choose a finite head from the
fixed envelope budget. Integral and tsum monotonicity bound every parameter's
tail by that same budget tail. The head is independent of the parameter.
Specialization to normalized `g ε` supplies conditional uniform small-noise
tails when the premises hold. Deriving this particular pointwise envelope
for the generic physical Gaussian is no longer an open implementation task:
the obstruction above rules out that route. Deriving cell-integral budgets
from NSR-S geometry remains open.

## Corrections to the earlier schema

A fixed `g` with a bound for all positive `ε` was incorrect for a noise-dependent
likelihood: a scale tending to zero would force that fixed mass to vanish.
The repaired schema uses `g ε` and a common small-noise window. Exact coverage
is stated explicitly. No posterior reassembly or nonlinear coarea equality
is asserted by this schema.
