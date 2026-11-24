# G2-2 affine C1 finite-determinant existential consumer blueprint (2026-09-24)

## Exact target

For every literal
`Q : AffineC1AlignedFirstNormalTubeCell q hnonescape` and positive noise,
construct a half-radius refinement `Q'`, a determinant bound `H`, and a
finite displayed normal constant `N` such that:

* `Q'.P.R = Q.P.R`, hence the allocation and anchored centre are unchanged;
* `Q'.P.squareRadius = Q.P.squareRadius / 2`;
* `Q'.P.cell ⊆ Q.P.cell`;
* `Q'.P.areaCertificate` remains typed at the same canonical indices `(0,0)`;
* `H ≠ ⊤` and `N ≠ ⊤`; and
* the analytic premises for **this `Q'`** imply the physical Gaussian
  slice-charge bound on **this `Q'.P.cell`**.

## Dependent analytic interface

Define `AffineC1DeterminantAnalyticInputs Q' prior epsilon` with exactly four
fields:

1. physical integrability on `Q'.P.cell`;
2. coordinate integrability on the selected-coordinate preimage of
   `Q'.P.cell`;
3. measurability of that coordinate cell; and
4. measurability of the literal frozen-Haar pullback of
   `affineAlignedLiveInverseCOVDensity Q'.P prior epsilon`.

The existential conclusion contains

```lean
AffineC1DeterminantAnalyticInputs Q' prior epsilon →
  physicalMass Q'.P ≤ N * sliceCharge ... 0
```

inside the scope of `∃ Q' H N`.  None of these premises may be stated for the
original `Q` and transported by cell inclusion without proof.

## Atomic proof skeleton

1. Apply `Q.exists_halfRadius_finite_determinantBound`.
2. Keep its literal `Q'`, `H`, same-`R` equality, half-radius identity, cell
   inclusion, finiteness, and exact determinant bound.
3. Define `N` to be the normal constant displayed by
   `G2_2AffineC1DeterminantGaussianNormalTube20260924`.
4. Derive `N ≠ ⊤` from `Q'.determinantNormalConstant_ne_top`.
5. Under analytic inputs for `Q'`, apply
   `Q'.lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge`
   using the exact determinant bound returned in step 1.

## Failure gate

The four analytic inputs depend on the refined cell and its selected chart
image.  Cell inclusion alone does not transport coordinate integrability or
global product-density measurability.  Therefore the theorem must retain the
implication under the existential `Q'`; moving these hypotheses outside as
facts about the original `Q` would change the theorem.

## Scope

This closes the finite determinant and structural normal-tube interfaces for
an existential same-allocation refined cell.  It does not prove the four
analytic premises, finiteness of `sliceCharge`, a uniform epsilon estimate,
posterior convergence, novelty, or priority.
