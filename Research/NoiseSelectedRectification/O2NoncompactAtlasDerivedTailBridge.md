# O2 noncompact atlas: derived tail bridge

`P1NoncompactAtlasDerivedTail.lean` is the formal global step after a local
nonlinear normal/coarea estimate.  It deliberately keeps three ingredients
separate:

1. A `SingleIntegralEnergyAtlasCertificate` carries one nonnegative,
   integrable geometric density `g_q` on literal allocated atlas cells.  It
   contains neither `Summable` nor a stored complement mass.
2. The new certificate records actual chart likelihood masses only on a
   certified positive noise window `0 < epsilon <= epsilon_max`, together
   with the local theorem
   `chart_likelihood_mass(epsilon,i) <= C * integral_{C_i} g_q`.
3. The same geometry certificate records a literal low-residual-energy cover
   for the union of the actual chart images.

From (1), countable additivity derives the summability and vanishing tails of
the cell integrals.  From (2), Lean proves the correctly ordered conclusion

\[
 \forall\eta>0\;\exists N\;\forall^\mathrm{eventual}\epsilon\downarrow0,
 \quad \sum_i T_{\epsilon,i+N}<\eta.
\]

The head is selected before the small-noise limit; no `epsilon`-dependent
summable envelope is introduced.  The proof is stronger on the certified
window, where the same head works for every positive `epsilon` in that
window.

From (3), the literal complement `U^c` has a real energy gap.  Hence its
actual Gaussian likelihood integral, divided by every fixed finite normal
power, tends to zero.  The module also retains the exact evidence identity:
allocated-chart series plus the literal complement.  Thus chart-tail control
cannot silently discard escaped near-level mass.

There is now a separate posterior-normalization conclusion as well.  If a
finite-head normal calculation proves the actual eventual evidence inequality
`c * epsilon^q <= Z_epsilon`, then
`literalComplement_posteriorWeight_tendsto_zero_of_eventual_evidence` proves
that the normalized posterior mass of the *literal* atlas exterior vanishes.
The evidence lower bound is an argument to the theorem, not a certificate
field: it cannot be fabricated from integrable chart geometry or from the
energy gap.  The combined theorem
`headTail_and_posteriorLiteralComplement_decay_of_eventual_evidence` therefore
exposes all three logically distinct ingredients—local COV, low-level cover,
and finite-head evidence—needed for global posterior tightness.

`O2SinusoidalNonproperWitness.md` gives a supplemental nonlinear nonproper
test case, `F(x,z)=sin(pi*(x-1/2))`, where the countable vertical-line fibre
has exact `sqrt(det(A^*A))=pi`, the actual `pi/J dH` integral is summable,
and periodic strips provide the literal complement gap.  It verifies that
these requirements are jointly non-vacuous, but does not stand in for their
general clean-fibre derivation.

## What remains nonlinear and cannot be hidden here

For general `F : R^d -> R^m`, O2 must still construct the measurable normal
atlas and prove the local bound in item 2 from the actual coarea/tube
calculation.  Concretely, this requires the rank-stratum normal derivative
`A`, the factor `sqrt(det(A^* A))`, chart/prior distortion, the physical
window `(L+1)/a`, and the distinct rescaled cost `(L+1)/a^2`.  It must also
derive the literal near-level cover from `F`, or replace it by a separately
proved escape-split bound.  Local cleanness and finite `G_q` alone do not
give that coverage.

This bridge is therefore a formal completion of the noncompact
`N`-then-`epsilon` bookkeeping, not a claim that the general nonlinear
coarea theorem or bounded-Lipschitz posterior law has been proved.
