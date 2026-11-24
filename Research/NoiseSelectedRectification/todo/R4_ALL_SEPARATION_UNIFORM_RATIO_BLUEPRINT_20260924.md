# R4 all-separation uniform-ratio and display-(13) kernel bridge — blueprint

## Lean-facing statements

For `m,n:ℕ` with `m,n>0`, `α≥0`, and every real `L`, establish:

1. strict positivity of `H m n L`;
2. the uniform ratio bound with the fixed maximum of the compact and
   large-positive constants; and
3. its equivalent unnormalised kernel inequality
   `∫ d_L(y)^α h(m,n,L,y) dy ≤ C(m,n,α) * H(m,n,L)`.

## Predecessors

* compact exact ratio on `0≤L≤2`;
* large positive exact ratio on `2≤L`;
* compact normalizer floor;
* exact kernel and weighted-integral negation reflection.

## Atomic skeleton

For `L≥0`, split by `L≤2 ∨ 2≤L`.  The compact floor gives strict positivity
in the first branch and the two-root positivity theorem gives it in the
second.  For `L<0`, rewrite `H(L)=H(-L)` by the exact negation transport and
reuse the nonnegative case.  For the numerator ratio, use the same split and
rewrite both numerator and denominator by exact reflection on the negative
branch.  Finally multiply the ratio inequality by the proved positive `H`.

## Falsification gate

Retire/narrow if the reflected numerator has a different weight, if reflected
normalizer orders/parameters differ, if `L=0` enters the scale route, or if
multiplication occurs without a strict normalizer positivity proof.

## Scope

This concerns only the literal R4 algebraic kernel and its normalized
nearest-contact moment.  It proves no selected-contact Hölder comparison,
probability law, TV/Scheffé, asymptotic, priority, or publication conclusion.
