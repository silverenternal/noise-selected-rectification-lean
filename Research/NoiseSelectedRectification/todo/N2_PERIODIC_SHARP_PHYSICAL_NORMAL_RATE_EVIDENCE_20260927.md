# N2 periodic sharp physical normal rate (2026-09-27)

**State:** passed obstruction atom; generic physical transport and common
`G_q` majorant are not closed.

`N2PeriodicSharpPhysicalNormalRate20260927.lean` proves on the **actual**
periodic physical sheet tube `|h| ≤ 1/2` that the existing normal-energy lower
bound `‖F(s,h)‖² ≥ h²/4` is sharp: equality holds at `(0,1/2)`.
For any `c > 1/4` it supplies that same physical point with
`‖F(s,h)‖² < c h²`.  More strongly, for **every fixed real multiplier** `C`
there is a positive noise scale at which the true likelihood at this point
exceeds `C exp(-c h²/(2ε²))`.  Thus no uniform-in-noise multiplicative
constant repairs the stronger frozen normal Gaussian rate on the entire
literal tube.

The proof uses the same physical map and tube as
`N2PeriodicOffFibrePhysicalEnvelope20260926.lean`; it does not introduce a
different allocation.  It **does not** establish that the endpoint lies in
any particular opaque canonical selected cell.  Consequently it cannot
alone refute a stronger bound on a suitably restricted selected chart image.
The generic same-cell distortion comparison, physical COV/area transport,
and countable weighted budget remain premises rather than established
outputs.  The intrinsic zero-section `G_q` still serves as an upper charge
where those separate comparisons are proved, but is not the actual evidence
coefficient (as the independent affine counterexample already shows).

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicSharpPhysicalNormalRate20260927.lean
exit 0; all three printed axiom sets are [propext, Classical.choice, Quot.sound]
```
