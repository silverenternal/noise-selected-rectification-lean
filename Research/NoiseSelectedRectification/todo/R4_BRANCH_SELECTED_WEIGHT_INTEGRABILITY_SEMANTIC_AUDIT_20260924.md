# R4 branch-selected weight integrability semantic audit

Date: 2026-09-24

`R4BranchSelectedWeightIntegrability20260924.lean` defines
`selectedContactWeight ρ δ L y = ρ (δ * nearestContact L y)` and proves:

- its Borel measurability for every function `ρ : ℝ → ℝ` and fixed `δ,L`;
- nonnegativity from nonnegativity of the two literal values `ρ 0` and
  `ρ (δ*L)`;
- an everywhere upper bound from upper bounds at those same two values;
- Lebesgue integrability of `selectedContactWeight ρ δ L * h m n L` under
  exactly `m>0,n>0`.

The absence of a global hypothesis on `ρ` is deliberate and sound: the
formal selector has finite range at fixed parameters, so only two real
values of `ρ` are evaluated.  The explicit bounded/nonnegative-contact
interface is retained for downstream use, but is stronger than needed by the
integrability theorem.

This does not establish a relation between `q` and a target branch density,
a Hölder comparison, selected-contact moment bound, normalized measure, TV
estimate, asymptotic statement, display (14), or any manuscript claim.
