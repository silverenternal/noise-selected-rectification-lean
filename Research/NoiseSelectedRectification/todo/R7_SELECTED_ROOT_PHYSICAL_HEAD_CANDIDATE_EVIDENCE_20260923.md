# R7 selected-root physical head candidate — 2026-09-23

Status: **focused Lean atom passed; not registered in the Lake root.**

Source: `R7SelectedRootPhysicalHeadCandidate20260923.lean`.

## Literal objects

For any cutoff sequence `T : ℕ → ℝ`, the atom defines

```text
H_n = { (x,y) | 0 < x^2 and x^2 <= T n },
rawHead_n = rawPhysicalMeasure.restrict H_n,
m_n = rawPhysicalMeasure(H_n),
candidate_n = m_n^{-1} • rawHead_n.
```

It also defines the real-valued head density as the raw density on `H_n` and
zero elsewhere.

## Verified statements

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R7SelectedRootPhysicalHeadCandidate20260923.lean
```

The source's axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.

The passed declarations establish:

1. `H_n` is Borel and its head density is measurable.
2. `rawHead_n` is exactly `scalarPhysicalReferenceMeasure.withDensity` of
   that head density.
3. `m_n < infinity`; hence `rawHead_n` is finite.
4. If `0 < m_n`, then `candidate_n univ = 1`.
5. The exact scale bookkeeping is
   ```text
   posterior.restrict H_n = Z_phys^{-1} • rawHead_n,
   posterior(H_n) = Z_phys^{-1} • m_n.
   ```
   Thus the candidate's denominator is `m_n`, whereas the globally
   normalized posterior restriction retains `Z_phys`.  These are distinct
   unless a further identity is proved.

## Boundary retained

This atom does **not** prove `0 < m_n` from a root hypothesis.  Establishing
that fact requires an explicit admissible root/cutoff condition (at minimum,
a nonempty physical head) and a positive-mass argument under the literal
product-Lebesgue density.  More importantly, it does **not** identify
`Z_phys - m_n` with `criticalPostRootTailMass n T`: that comparison still
requires the branch-aware square Jacobian and the physical-to-equation-(49)
scale cancellation.  Therefore this is not an `L1`, total-variation, or tail
identity.
