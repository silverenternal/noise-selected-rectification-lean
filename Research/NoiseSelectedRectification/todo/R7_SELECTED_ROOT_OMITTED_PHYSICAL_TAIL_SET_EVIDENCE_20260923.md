# R7 selected-root omitted physical tail: verified set/mass bridge

**Status: verified atomic bridge; the equation-(49) integral bridge remains open.**

`R7SelectedRootPhysicalOmittedTailSet20260923.lean` proves, for the literal
selected-root physical head,

\[
H_{T,n}^{c}=\{x=0\}\cup\{T_n<x^2\}.
\]

It then uses the already verified product-Lebesgue nullity of the complete
physical fibre `x=0` to prove exact equalities of both raw and globally
normalized physical omitted mass with the strict literal square-tail mass.
No negligible-set assertion is assumed.

The unresolved analytic edge is narrower: identify that strict physical tail
mass with the truncated equation-(49) tail integral.  Doing so still requires
an audited Fubini restriction of the physical `(x,y)` raw density followed by
both signed `x\mapsto x^2` branches and their Jacobians.  The existing
`R7PhysicalEquation49TwoBranchAtom20260923.lean` proves the latter coordinate
identity, but does not yet supply the physical restricted-density/Fubini
identification.

Validation: `lake env lean
Research/NoiseSelectedRectification/R7SelectedRootPhysicalOmittedTailSet20260923.lean`
passes, and each exported theorem's `#print axioms` contains no `sorryAx`.
