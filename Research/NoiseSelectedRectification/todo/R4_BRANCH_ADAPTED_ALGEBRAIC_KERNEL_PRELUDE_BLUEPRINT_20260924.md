# R4 branch-adapted algebraic-kernel prelude: blueprint

- **Claim.** Establish only the literal pointwise producers shared by the
  manuscript's display (13): nonnegativity of
  `h m n l y = exp (-(y^(2m)(y-l)^(2n))/2)`, simultaneous reflection, and
  the physical nearest-contact distance identity.
- **Typed inputs.** Natural contact orders `m,n`; real separation `l`,
  coordinate `y`, and nonnegative physical scale `delta` for the last item.
- **Atoms.** (1) unfold `Real.exp` for positivity; (2) use evenness of
  `2*m` and `2*n` to reflect both polynomial factors; (3) reuse the existing
  branch-selector geometry theorem rather than restating a selector.
- **Failure gate.** This prelude must not state `Integrable h`, a Lebesgue
  reflection identity, a contact-moment bound, a normalizer, probability law,
  or TV conclusion.  Those require measure-theoretic producers not present in
  the pointwise calculation.
