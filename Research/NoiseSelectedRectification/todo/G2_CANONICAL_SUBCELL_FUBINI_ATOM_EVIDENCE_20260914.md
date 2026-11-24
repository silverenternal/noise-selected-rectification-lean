# G2 canonical Borel-subcell Fubini atom

Status: `passed` as a restricted measure-theoretic predecessor; it is not a
relative coarea theorem.

## Lean-checked result

`P2NSRSCanonicalSubcellFubini.lean` proves the following generic product
statement under explicit `IntegrableOn`, Borel-domain, and Borel-section
premises:

```text
integralOn(B, g, mu.prod nu)
  = integral_a integralOn({t | (a,t) in B}, fun t => g(a,t), nu) mu.
```

For a literal `canonicalOwnedCoordinateSubcell`, the theorem
`canonicalOwnedCoordinateSubcell_fubini_admissible` discharges its Borel
domain and every-section Borel premises from the existing canonical COV
certificate and Borel physical subcell hypotheses.  The pointwise theorem
`canonicalOwnedCoordinateSubcell_indicator_eq_tangentSection_indicator`
identifies the generic section with the existing named
`canonicalOwnedTangentSection`.

Validation run from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSubcellFubini.lean
```

The three printed declarations depend only on:

```text
propext, Classical.choice, Quot.sound
```

## Exact boundary

This atom integrates in the *raw coordinate product measure*.  It does not
assert any of the following:

1. that a physical Gaussian likelihood pulled through the nonlinear local
   COV chart supplies the required `IntegrableOn` premise;
2. that its square-Jacobian weight has a uniform normal-tube estimate; or
3. that the `a = 0` tangent section has measure equal to, or bounded by, the
   literal allocated Hausdorff slice charge.

Thus it removes the Borel/Fubini-domain part of the G2-2 bridge, while the
nonlinear relative-COV/Hausdorff comparison in
`G2_SAME_CELL_CANONICAL_COAREA_BLOCKER_20260914.md` remains open.
