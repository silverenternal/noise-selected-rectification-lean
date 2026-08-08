# CM3 Balanced-Phase Conditional-Moment Derivation

Status: CM3 mechanized, 2026-08-04. Exact algebra, the all-integer phase
covering, the exhaustive posterior quotient, the strip-uniform denominator,
and the final uniform linear conditional-moment estimate are Lean-proved.

## 1. Exact radial law and parameter strip

Put

```text
a=(1-t)sqrt(1-c),  g=|a-t|,  theta(R)=kappa(R-4),  R=|x|_2^2.
```

The actual centre has squared output radius

```text
s(R)^2 = R[(a-t)^2+4at cos(theta(R)/2)^2].                 (1)
```

`RadialTwistOUContractedBalanceTime.lean` proves that the unique balance time
is `t*(c)=sqrt(1-c)/(1+sqrt(1-c))` and

```text
a-t=(1+sqrt(1-c))(t*(c)-t).
```

Thus `g<delta` is one genuine time strip, not a collection of unidentified
singular times.

## 2. Good phases and caustic tubes

For fixed nonzero `kappa`, the odd-phase squared radii are

```text
R_n=4+(2n+1)pi/kappa,       R_(n+1)-R_n=2pi/kappa.         (2)
```

Use absolute spacing for negative `kappa`.  Choose, for example,
`gamma=1/2`.  The good region is `|cos(theta/2)|>=gamma`; its complement is a
disjoint union of squared-radius tubes around the physical `R_n`, of half-width
`pi/(3|kappa|)`.  Equation (1) gives

```text
good: s(R)^2 >= [g^2+4at gamma^2]R,
R=R_n: s(R_n)^2=g^2 R_n.
```

At exact balance every caustic circle collapses, whereas each adjacent even
phase has `s(E_n)^2=(a+t)^2E_n`.  These identities, including (2), are already
machine checked.  No off-balance coercivity is used.

## 3. Exact Gaussian tube weights

In polar squared-radius coordinates the normalized planar Gaussian is

```text
dGaussian = (1/2) exp(-R/2)dR * dphi/(2pi).
```

Consequently a fixed-width tube about `R_n` has zeroth-moment weight bounded
by `C exp(-R_n/2)` and first-source-moment weight bounded by
`C sqrt(R_n+w) exp(-R_n/2)`.  The positive tail of both series is summable;
the negative physical prefix is finite.  The first-moment statement is proved
as `summable_sqrt_positiveCausticRadiusSq_mul_exp_half`.  This prevents the
infinitely many collapsed circles from being silently discarded.

For a cutoff `Rcut`, summing only tubes with `R_n>Rcut^2-w` gives a geometric
tail of order

```text
C(1+Rcut) exp(-(Rcut^2-w)/2).                             (3)
```

Equation (3), rather than a false caustic coercivity bound, controls the bad
phase contribution to the genuine first-moment numerator.

## 4. Angular likelihood retention

Rotation equivariance implies that at fixed `R`, the centre has radius `s(R)`
and its direction is uniform as the source angle varies.  If
`rho=|z|_2`, and `psi` is the angular mismatch, then exactly

```text
|z-G(x)|_2^2 = (rho-s)^2+2rho s(1-cos psi)
             <= (rho-s)^2+rho s psi^2.                   (4)
```

Retain the positive-measure arc

```text
|psi| <= omega := min(1,sqrt(v/max(rho s,v))),
v=(1-t)^2c.
```

On this arc (4) is at most `(rho-s)^2+v`, so the actual Gaussian likelihood
is at least its radial-mismatch value times `exp(-1/2)`, on angular fraction
`omega/pi`.  A single aligned ray has zero measure and is not an admissible
denominator argument.

## 5. Phase-selected denominator

First take the nondegenerate box

```text
0<c_min<=c<=c_max<1, |kappa|>=kappa_min>0,
t in [0,T], g<delta, and t>=tau>0.
```

Choose `delta<tau/2`.  Even-phase peaks and their adjacent odd minima bracket
every sufficiently large `rho`; the intermediate value theorem gives a true
radial root `s(R_z)=rho` with

```text
sqrt(R_z) <= C0+C1 rho,                                  (5)
```

where the constants use the positive lower bound for `t*(c)` and the squared
spacing `2pi/kappa_min`.  Bounded `rho` is handled by the origin neighbourhood.
Angular equivariance turns the radial root into a vector preimage of `z`.

The proved local Lipschitz estimate at this preimage is
`L_z<=C(1+rho^2)`.  A source box of radius `min(1,1/L_z)` maps into a fixed
likelihood ball.  Combining its true Gaussian mass with (4) yields

```text
D(z) >= C_D exp(-C_2 rho^2)/(1+rho^2)^2,                 (6)
```

with an additional explicit polynomial angular-arc factor if only (4), rather
than an exact vector root, is used.

## 6. Genuine numerator/denominator quotient

Split the actual source first moment at `r=S(1+rho)` and split the outer set
again into good phases and the disjoint bad tubes.

- The inner contribution is at most `S(1+rho)D(z)`.
- Good-phase sources use (1) and likelihood separation.
- Bad-phase sources use the summed Gaussian tube first moments (3), retaining
  the kernel height but never claiming coercivity.

Choose `S` so that the negative quadratic exponent in both outer estimates is
strictly stronger than `C_2` in (6).  The remaining factor is a polynomial
times a decaying Gaussian, hence globally bounded.  This gives the intended
actual quotient

```text
E[||X|| | Z_t=z] <= A+B||z||.                            (7)
```

## 7. Degenerate branches and falsification gate

The above constants are not uniform as `t->0` or `kappa->0`.  These cases must
be proved separately: `kappa=0` is a linear Gaussian centre; small `t` uses a
fixed origin neighbourhood and Gaussian source tails.  A proof may combine
these branches only after their constants are uniform on overlapping closed
parameter sets.

No counterexample to (7) is currently identified at positive noise.  However,
if the phase-root bound (5), angular retention (4), or tube tail (3) fails
uniformly on the declared box, CM3 must stop and exhibit that parameter/target
sequence.  It must then downgrade C2 to an almost-everywhere regular
Lagrangian-flow statement rather than assume the desired quotient.

## 8. Mechanized status (2026-08-04)

The following parts of the derivation now have direct Lean counterparts:

- exact half-angle energy, all-index tube spacing, and pairwise disjointness;
- a global trigonometric covering over `n : ℤ`: distance at least `eta` from
  every zero `pi/2+n*pi` implies `sin eta <= |cos theta|`; the floor-based
  proof covers negative and positive phases and assigns closed-tube endpoints
  to the bad set;
- actual planar standard-Gaussian mass and restricted first moment of each
  source tube, plus summability and vanishing remote tails for both series;
- an explicit target-adaptive remote caustic index and a shifted-tail
  factorization exposing its leading negative quadratic Gaussian exponent;
- actual good-phase energy/product-norm coercivity across the balance strip,
  fixed-cutoff likelihood separation, and a genuine outer posterior numerator
  bound;
- actual likelihood-weighted first-moment bounds for one tube and for the
  complete disjoint positive-tube union;
- the canonical matched angular width
  `sqrt(v)/(1+rho)` and its positive-width interval-integral likelihood lower;
- an exact-balance phase-selected preimage, a fresh actual denominator lower,
  and a normalized actual bad-tube numerator/denominator quotient;
- an exhaustive exact-balance core/good/all-integer-bad source partition and
  a genuine final quotient in
  `RadialTwistBalancedFinalQuotient.lean`. Its bad numerator is the actual
  likelihood-weighted set integral, not a scalar surrogate.

The final closure is split into inspectable modules.  The finite physical
negative prefix is absorbed into the explicit target-adaptive core and only
the remote positive tail remains. `RadialTwistBalancedStripDenominator.lean`
constructs one actual source neighbourhood valid across the strip;
`RadialTwistBalancedStripRadialDenominator.lean` factors its mass as
`D exp(-b rho^2)(1+rho^2)^(-2)`.  The radial numerator module bounds the good
phase by `H_g exp(-b_g rho^2)` and the complete remote tail by
`H_b(1+rho)exp(-b_b rho^2)`.  Parameter selection chooses one `S` before
`t,z`, with both `b_g>b` and `b_b>b`.  Finally,
`RadialTwistBalancedStripLinearMoment.lean` absorbs the remaining quartic and
quintic factors and proves (7) for the genuine posterior integrals throughout
the declared strip.  Its axiom report contains only `propext`,
`Classical.choice`, and `Quot.sound`.
