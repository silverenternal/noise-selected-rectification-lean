# R7 a.e. inverse factorization — blueprint

**Stage:** 02 coordinate/reference bridge.  
**Status:** completed as a base-reference theorem; actual D/Q use remains open.

For `A > 0`, define the selected inverse on escape coordinates by
\[
 I_A(\sigma,y)=(e^{Ay}-1,\;1\text{ if }\sigma=true\text{ else }-1).
\]
For a measurable square/sign density `w`, set
\[
 \widetilde w(\sigma,y)=1_{y>0}\,w(I_A(\sigma,y)).
\]

The required proof obligations were:

1. prove `I_A` is measurable;
2. prove `I_A (escapeBaseMap A (squareSignMap x)) = squareSignMap x` for
   `x ≠ 0`;
3. prove the mapped coordinate is in `y>0` for `x ≠ 0`;
4. transport these facts from Lebesgue measure via `squareSignMap`, using
   `Real.volume_singleton` for precisely the fibre `{0}`;
5. construct `AEFactorsThroughEscape A w`, then invoke the already checked
   weighted base CoV.

This is a reusable coordinate theorem.  The same Lean artifact also proves
measurability of `taggedNormalMarginal` and applies it to literal `D L beta`.
It also proves `measurable_Q` and the exact tagged-reference Q normal-marginal
escape representation `escapeProjected_Q_eq_escapeInverseDensity`.  It does
**not** yet compose the positive selected-head physical candidate transport,
compare D with Q after escape, or establish any convergence claim.
