# G1: unrestricted cell-envelope equivalence

Fix a measure `mu`, a countable measurable disjoint cell family `C_i`, and
one a.e.-measurable nonnegative extended-real integrand `g`. A **bare** cell
envelope is a family `e_i` a.e.-measurable on `C_i`, dominating `g` there,
whose cell integrals have finite sum. There are no chart, derivative, noise,
Jacobian, or physical likelihood constraints in this definition.

Prove that such an envelope exists if and only if `g` has finite integral
on the union of the cells. Forward: integral monotonicity and countable
additivity. Reverse: choose `e_i = g`. For a named integration domain, retain
the explicit equality between that domain and the cell union.

This identifies an interpretation for which strict non-equivalence is false.
It does not decide equivalence with a geometrically prescribed finite-noise
majorant. The NSR-S retirement gate still requires that actual predicate to be
specified and compared. No supplied envelope is added to the NSR-S class.

Validation: compile the new Lean declaration, check its trusted boundary,
and register it in the default build and boundary imports. Do not infer a
global integral from cells without a coverage hypothesis.
