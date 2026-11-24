# N1 Gaussian-tail intrinsic constraint blueprint (2026-09-24)

## Literal chain

1. Retain the exact physical cylinder
   `affineExplicitProductChart qPhysical ⁻¹' (affineUniformNormalWindow R ×ˢ univ)`.
2. Its complement is definitionally the first-coordinate event for
   `(affineUniformNormalWindow R)ᶜ`.
3. Apply the already proved arbitrary-Borel exact Gaussian marginal to this
   complement event.
4. Apply `1 - ·` to the normalized cylinder upper bound. Order reverses, so
   the result is a **lower** bound on Gaussian tail mass.
5. At `R = 1`, positivity of the Gaussian interval mass contradicts a zero
   intrinsic charge and hence proves strict positivity of that charge.

## Claims

- Exact physical-complement/standard-Gaussian-tail equality.
- `1 - B_R ≤ GaussianTail(R)`, where `B_R` is the existing literal intrinsic
  cylinder budget.
- `0 < intrinsicMeasure q ... zeroFibre` for every `q`.

## Direction audit

The existing cylinder theorem is an upper bound. It cannot imply an upper
bound on its complement. The valid new statement is the reversed complement
inequality above. No asymptotic limit is used to manufacture extra strength.
