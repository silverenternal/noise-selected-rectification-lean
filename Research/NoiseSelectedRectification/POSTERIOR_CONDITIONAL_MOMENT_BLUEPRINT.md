# Posterior Conditional-Moment Blueprint

Status: C2 continuation blueprint, 2026-08-04.  This note starts from the
actual likelihood and the exact radial-twist centre.  Candidate estimates are
not Lean theorems until their named atoms compile.

## Target and exact reduction

For fixed `0 < c <= 1` and `T < 1`, the continuation target is

```text
sup_{0 <= t <= T} E[||X|| | Z_t=z] <= A_T + B_T ||z||.
```

`RadialTwistPosteriorVelocityGrowth.lean` proves that this estimate gives
linear growth of the actual posterior velocity and hence supplies the missing
no-escape input after local Picard existence.  The conditional moment is the
ratio of the complete source first moment to the complete denominator; neither
the outside source nor low-likelihood branches may be removed.

## Fatal correction: the balance surface

Write

```text
a(c,t) = (1-t) sqrt(1-c),
G_(c,t)(x) = a(c,t) x + t R_(theta(x)) x.
```

The implemented target is a rotation, not `x + R_theta x`.
`RadialTwistOUContractedCoercivity.lean` therefore proves the true identity

```text
|G_(c,t)(x)|_2^2
  = (a^2+t^2+2at cos(theta(x))) |x|_2^2
```

and the lower coefficient `|a-t|`.  It also certifies an exact physical
nonzero source with `G(x)=0` when `a=t`.  Any proof using a positive uniform
coercivity constant across that surface is rejected.

## Atomic dependency graph

```text
CM0  exact conditional-moment velocity reduction                         [Lean proved]
CM1  exact radial energy identity + cancellation counterexample           [Lean proved]
 |
 +--> CM2 off-balance tail ratio, |a-t| >= delta
 |      - radial output surjectivity with radius <= ||z||/delta [Lean proved]
 |      - lift the radial root by an explicit angular compensation       [Lean proved]
 |      - quantify a source neighborhood mapped near z and lower-bound D(z)
 |                                                                    [Lean proved]
 |      - split ||x|| <= K_delta (1+||z||) from its complement
 |      - the inner contribution is already linear                  [Lean proved]
 |      - compare the coercive likelihood tail with the explicit positive
 |        denominator contribution; exact quotient atom             [Lean proved]
 |      - close the remaining scalar exponential-versus-polynomial estimate
 |        uniformly on the declared compact parameter box
 |                                                                    [Lean proved]
 |
 +--> CM3 balanced phase decomposition, |a-t| < delta
        - exact balance-time graph and equivalent time strip          [Lean proved]
        - exact half-angle good/bad phase energy split                [Lean proved]
        - bad phases: squared-radius spacing of odd-pi tubes          [Lean proved]
        - sum exact Gaussian prior zeroth and first-moment weights    [Lean proved]
        - retain angular likelihood on a positive-width arc          [Lean integrated]
        - exact-balance phase-selected O(1+||z||) preimage budget     [Lean proved]
        - exact-balance actual local posterior denominator            [Lean proved]
        - near-balance peak/valley IVT bracket                        [Lean proved]
        - integrate the all-integer caustic tail and absorb its negative prefix
                                                                      [Lean proved]
        - construct one actual denominator on the quantitative time strip
                                                                      [Lean proved]
        - compare both numerator exponents with its radial factorization
                                                                      [Lean proved]
        - prove a uniform linear bound throughout the balance strip   [Lean proved]
             |
 +--> CM4 combine CM2/CM3 on [0,T]
                      |
                      +--> CM5 linear velocity growth + Gronwall radius
                                                               [Lean conditional]
                               + construct the local Picard theorem from an
                                 arbitrary restart time s<T              [Lean proved]
                               + use compact-ball uniqueness to patch local
                                 intervals to [0,T]
```

## Required statements

### CM2: off-balance quotient

The theorem must quantify `delta > 0` and return finite `A(delta), B(delta)`
for every physical parameter with `|a-t| >= delta`.  A numerator tail bound
without a denominator lower bound is not sufficient.  A denominator floor on
a fixed observation ball is not sufficient for all `z`.

`RadialTwistOUContractedLocalDenominator.lean` now constructs, for every
off-balance target, an actual bounded source preimage, an explicit source
neighbourhood mapped into a likelihood ball, and a positive finite
target-dependent lower bound for the real posterior denominator.  This is the
correct denominator atom: it decays with the Gaussian cost of the controlled
preimage and is not misreported as a global floor.

`RadialTwistOUOffBalanceConditionalMoment.lean` now performs this matching at
the integral level.  For the actual source first moment `M`, actual denominator
`D`, and every `R >= 4||z||/delta`, it proves

```text
M(z)/D(z)
 <= R
    + posteriorKernelReal(c,t,(delta R/4)^2) * E_gamma[||X||]
      / targetDependentDenominatorLower(kappa,c,t,eta,z).toReal.
```

Every term is a compiled concrete integral or explicit formula; no posterior
branch is discarded.  To finish the uniform scalar inequality, fix

```text
K >= 0, 0 < c_min <= c <= c_max <= 1,
0 <= t <= T < 1, delta > 0,
|kappa| <= K, |a(c,t)-t| >= delta.
```

Set `v_min=(1-T)^2 c_min`, `v_max=c_max`, choose `eta=1`, and use the tunable
cutoff

```text
R_S(z)=S(1+||z||)/delta,
S >= 4,  S^2/(32 v_max) > 2/delta^2.
```

The proved preimage budget gives
`radiusSquared(x_z) <= 2||z||^2/delta^2`.  Hence

```text
targetLocalScale(z) <= C_L(1+||z||^2),
C_L = 4 + 12 K (1 + 2/delta^2),
D(z) >= C_D exp(-2||z||^2/delta^2)/(1+||z||^2)^2
```

for an explicit `C_D>0` depending only on the displayed parameter box.  The
tail factor is at most

```text
C_N exp(-S^2(1+||z||)^2/(32 v_max)).
```

The strict exponent slack therefore leaves a bounded quartic-polynomial times
decaying Gaussian. `RadialTwistOUOffBalanceConditionalMoment.lean` proves its
global boundedness by tail convergence plus compact continuity, substitutes it
into the actual numerator/denominator quotient, and exports
`exists_compact_linear_posteriorConditionalFirstMoment_bound`:

```text
posteriorConditionalFirstMoment(kappa,c,t,z) <= A_delta + B_delta ||z||
```

uniformly over the displayed compact box. Its axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`. Thus CM2 is closed. The
minimal cutoff `1+4||z||/delta` may lack this slack and must not be used to
claim the linear theorem; CM3 remains necessary near the balance surface.

### CM3: balanced caustic annuli

`RadialTwistOUContractedBalanceTime.lean` proves that the balance surface is
the single graph

```text
t_*(c)=sqrt(1-c)/(1+sqrt(1-c))
```

and the exact factorization

```text
a(c,t)-t=(1+sqrt(1-c))(t_*(c)-t).
```

Thus a small-coercivity strip is a quantitatively controlled time strip around
one physical time, not an unspecified bad set.  This geometric reduction does
not itself estimate the posterior and is standard infrastructure.

`RadialTwistBalancedPhaseGeometry.lean` proves the true half-angle energy
split, even/odd endpoint energies, exact squared-radius spacing, and
summability of the Gaussian caustic weights both with and without the source
first-moment factor. `RadialTwistBalancedRadialPreimage.lean` constructs
genuine vector preimages at exact balance with an explicit quadratic
squared-radius budget and proves the general near-balance even-peak/odd-valley
IVT bracket. `RadialTwistBalancedLocalDenominator.lean` feeds that preimage
into a new target-dependent lower bound for the actual posterior denominator;
it does not invoke the singular off-balance inverse budget.
`RadialTwistBalancedAngularRetention.lean` proves the actual
angular mismatch formula and a pointwise likelihood lower bound on every
positive-width arc satisfying the variance budget, together with its actual
interval-integral lower bound. `RadialTwistBalancedBadTubeMass.lean` lifts the
scalar caustic series to actual planar standard-Gaussian tube masses and
restricted source-first moments and proves both envelope series summable.
`RadialTwistBalancedBadTubeQuotient.lean` now substitutes the complete
disjoint positive-tube numerator into the independently constructed exact-
balance denominator and proves a genuine normalized bad-phase contribution
bound. `RadialTwistBalancedRemoteTubeCutoff.lean` selects an explicit
target-scale-dependent caustic index and factors the shifted first-moment tail
into its leading negative quadratic Gaussian exponent times a fixed summable
profile. `RadialTwistBalancedGoodPhaseNumerator.lean` proves actual
good-half-angle coercivity across the balance strip, converts it to a fixed
likelihood separation, and bounds the genuine likelihood-weighted outer
source-first-moment integral. `RadialTwistBalancedPhaseCovering.lean` closes
the global trigonometric covering over every integer period, including
negative phases and closed-tube endpoints, and transfers it exactly to the
affine squared-radius caustic lattice.
`RadialTwistBalancedFinalQuotient.lean` proves the exhaustive actual
core/good/all-integer-bad decomposition. The subsequent all-integer-tail and
strip modules absorb the finite negative prefix into the core, construct a
fresh denominator valid throughout the quantitative balance strip, and give
explicit radial Gaussian profiles for both numerator branches and the
denominator. `RadialTwistBalancedStripParameterSelection.lean` selects one
source scale before `t,z`, with strict exponent slack for both good and bad
phases. `RadialTwistBalancedStripLinearMoment.lean` completes the scalar
polynomial-times-Gaussian comparison and proves the genuine uniform linear
conditional first-moment estimate. Thus CM3 is closed; C2 now returns to
patching the local/restart characteristics using the CM2/CM3 growth bounds.
The full calculation and the separate degenerate parameter branches are
recorded in `BALANCED_PHASE_CONDITIONAL_MOMENT_DERIVATION.md`.

For `kappa != 0`, odd-`pi` levels satisfy

```text
kappa (r_n^2 - 4) = (2n+1) pi.
```

The proof must use their actual spacing in squared radius and the exact planar
Gaussian radial law.  It must control both zeroth and first source moments.
At `t=1/2, z=0`, `RadialTwistMidpointPosteriorVelocity.lean` already proves the
full velocity is zero, but that symmetry point alone does not imply the
uniform conditional-moment estimate.

Degenerate parameter cases (`kappa=0`, absent positive caustic radii, and
`c=1`) receive separate elementary branches rather than being hidden in a
division by `kappa`, `|a-t|`, or a radial derivative.

### CM4--CM5: uniformity and continuation

The final constants must be uniform for all `t in [0,T]`; pointwise constants
cannot be patched into a continuation theorem. `RadialTwistCM4CoverObstruction.lean`
now proves that the existing theorem domains are not a cover: for every fixed
positive CM2 coercivity gap there is an explicit physical `t,z` with smaller
nonzero gap that also lies outside the target-dependent CM3 strip, and the
infimum of the present strip radius over observations is zero. Directly
patching CM2 and CM3 is therefore formally rejected.

The positive CM4 route now has its geometric and denominator layers in Lean.
`RadialTwistNearBalancePreimage.lean` selects a fresh phase root at the actual
time, including a separate small-target IVT branch, with squared-radius budget
`O(1+||z||^2)`. `RadialTwistNearBalanceDenominator.lean` builds a genuine
source box around that root, and
`RadialTwistNearBalanceRadialDenominator.lean` factors the resulting lower
bound into a radial Gaussian profile. `RadialTwistCM4RelativeRegimeCover.lean`
then proves a uniform dimensionless cover: every physical time is either in a
fixed positive-gap CM2 region or satisfies the relative phase condition for
the fresh-root transition region. This repairs the earlier shrinking-strip
failure without moving an exact-balance root across time.

`RadialTwistNearBalanceQuotient.lean` connects the exhaustive core/good/bad
numerator decomposition to the new denominator, while
`RadialTwistNearBalanceRadialNumerator.lean` supplies compact-uniform radial
profiles for both numerator pieces. `RadialTwistNearBalanceLinearMoment.lean`
performs the exponent/parameter selection, and
`RadialTwistCM4UniformConditionalMoment.lean` combines the transition bound
with CM2 into one uniform `A+B||z||` pair on every compact preterminal box.
CM4 is therefore closed.

CM5 is closed in `RadialTwistPosteriorMaximalContinuation.lean`. Its
extendable-time set contains only times reached by genuine posterior ODE
segments. CM4 and Grönwall place every such segment in one ball; compact-ball
uniqueness makes segments agree on overlaps; the resulting endpoint modulus
turns increasing terminal times into a Cauchy family. The limit curve retains
the derivative equation in the interior and continuity at the limiting
endpoint, proving the extendable-time set closed. Restarting Picard at the true
endpoint gives strict extension. Hence the supremum is `T`, without either
property supplied as an assumption, and a genuine posterior characteristic
exists on every compact preterminal interval.

The restart-time local Picard
construction is now proved. `RadialTwistPosteriorCharacteristicGronwall.lean`
also proves that the target CM4 conditional-moment estimate gives an explicit
finite ball containing every already-constructed actual solution on `[0,T]`.
The exported `ForwardPosteriorSegment` retains the every-time derivative form;
its integral equation is derived independently. Endpoint integrability as
`T -> 1`, terminal tracking, and refresh-uniform control remain later gates and
are not consequences of CM5.

## Counterexample and promotion gates

- Keep `explicit_physical_cancellation` as a regression test.
- Keep the product-max norm/Euclidean-energy conversion explicit.
- Do not assume a global inverse or single posterior branch.
- Do not use the fixed-centre terminal limit as a fixed-time `c -> 0` result.
- Do not promote endpoint existence from compact-preterminal continuation alone.
- Only CM4 with one uniform pair `(A_T,B_T)` may become a parent of CM5.

The earlier fixed-gap-plus-target-strip split is insufficient by the certified
cover counterexample. The corrected split—fixed-gap CM2 plus the uniform
relative-gap actual-time phase-preimage regime—is now proved. CM3 remains an
independently valid stronger estimate on its own strip, but it is no longer
asked to cover the transition. C2 compact-preterminal existence is now
promoted by closedness plus the supremum theorem. It must not be described as
an endpoint theorem until the common `L1` terminal envelope and tracking gates
are proved.
