# Obstruction-Aware Quantitative Frobenius Blueprint

## Outcome of the first identity gate

The maximal QFUS sentence is rejected as a theorem statement, not merely left unproved:

1. “all explicit topological obstructions vanish” names no mathematical object;
2. “close” has no topology and does not quotient gauge/diffeomorphism symmetries;
3. bracket coefficients are not scale invariant unless metric, frame normalization, geometry scale, and derivative bounds are fixed.

The local codimension-one part is substantially covered by 1990s homotopy/Hodge results. The route is narrowed to the programme below.

## Counterexample ledger

### C1 — coordinate scaling

On `R^3` set

```text
X = partial_x
Y_a = partial_y + a x partial_z
alpha_a = dz - a x dy.
```

Then `X, Y_a` lie in `ker alpha_a` and `alpha_a([X,Y_a]) = a`. Under `z' = s z`, the pushed-forward frame is `X, Y_(s*a)`. Thus the raw bracket coefficient changes from `a` to `s*a` although the plane field was only re-coordinatized. The Lean file proves the push-forward identities and that `s = epsilon/2` makes a nonzero coefficient smaller than any prescribed `epsilon > 0`.

**Consequence:** an unnormalized coefficient defect is rejected. A viable defect must use the Levi tensor and a fixed bounded-geometry scale.

### C2 — small contact defect is not exact involutivity

The same family is exactly involutive iff `a = 0`. Choosing `a = epsilon/2` gives arbitrarily small, nonzero Frobenius defect while remaining non-involutive.

**Consequence:** a correction theorem needs a genuine error-bound/coercivity mechanism. This example does not refute closeness to the horizontal foliation.

### C3 — holonomy is not a Frobenius obstruction

A suspension of a nonidentity return map is already foliated and has zero local bracket defect. The Lean finite-suspension model uses translation on `ZMod 2` and proves that zero local defect coexists with a nontrivial return map.

**Consequence:** finite/trivial holonomy may be required for local product stability or leaf shadowing, but nontrivial holonomy cannot be an obstruction to integrability itself.

### C4 — characteristic classes are genuine global obstructions

Bott's theorem gives a necessary condition for a codimension-q foliation: the rational Pontryagin ring of its normal bundle vanishes above degree `2q`. Plane fields whose quotient bundle violates this cannot be corrected to a foliation inside the same nearby bundle class.

**Consequence:** the global problem must fix the plane-bundle homotopy class and state explicit characteristic-class conditions before asking for analytic correction.

## Replacement programme

### Intrinsic normalized defect

Let `(M,g)` be Riemannian, let `D` be a `C1` rank-`k` subbundle, and let `Q_D = I-P_D` be orthogonal projection onto `D`'s normal bundle.  At `p`, define

```text
Levi_D,p : exterior_square(D_p) -> D_p^perp
Levi_D,p(u wedge v) = Q_D [U,V]_p,
```

where `U,V` are arbitrary local `D`-valued extensions.  The value is independent of the extensions.  On a compact region with geometry scale `0 < r <= inj_g(M)`, the dimensionless defect is

```text
delta_r(D) = r * sup_p operator_norm(Levi_D,p).
```

The norm is induced by `g` on `exterior_square D` and `D^perp`; hence it is invariant under every `O(k) x O(n-k)` frame change.  A Holder-strengthened version may add `r^(1+alpha) [Levi_D]_(C0,alpha)`, but only after the fiber comparison is fixed by Levi-Civita parallel transport inside the injectivity radius.  A raw array norm, an unscaled bracket coefficient, or a Holder seminorm comparing different fibers without transport is rejected.

`QFUSAffineCodimTwo.lean` verifies the minimal higher-codimension instance: for rank two and codimension two, `exterior_square(D)` is one-dimensional and the squared operator norm is the squared Euclidean norm of the two-component Levi vector.  It is unchanged by the full domain-orientation and normal-plane orthogonal gauge parameterization.

### Modulo-diffeomorphism distance: retained and retired definitions

On a fixed compact `(M,g)`, define the scale-normalized projector distance

```text
d_1,r(D,E) = sup |P_D-P_E| + r * sup |nabla P_D-nabla P_E|.
```

The retained quotient is by ambient **isometric diffeomorphisms**:

```text
d_iso,r([D],[E]) = inf_{phi in Isom(M,g)} d_1,r(D, phi^* E).
```

For compact `M`, `Isom(M,g)` is compact and acts isometrically, so this is a genuine metric on its orbits.  It removes coordinate/isometric gauge without changing the geometry used to normalize the defect.

The superficially broader expression `inf_(phi in Diff(M)) d_1,r(D,phi^*E)` is retired: arbitrary diffeomorphisms do not preserve the fixed metric or the `C1` norm and can rescale the same raw defect, exactly as the coordinate-dilation example shows.  A future full-Diff formulation must compare pairs `(g,D)` and pull back **both** entries, or impose an explicit distortion budget; until such a configuration metric is chosen, it is an alignment functional, not a quotient distance.

### Restricted positive theorem: affine codimension two

For affine graph fields over `(x,y)` with two normal coordinates, let `A` be the coefficient of `y` in `X`'s normal component and `B` the coefficient of `x` in `Y`'s normal component.  Then the Levi vector is `B-A`, and the model is involutive exactly when `A=B`.  The symmetrized model

```text
A_* = B_* = (A+B)/2
```

is involutive and minimizes the squared coefficient distance among all involutive affine models.  The exact value is

```text
dist_sq((A,B), involutive affine models) = |B-A|^2 / 2.
```

This is now proved in Lean, including attainment and the lower bound for every competing involutive correction.  It is a calibration theorem for normalization and coercivity, not a claim of a new manifold theorem; the nonlinear step and diffeomorphism slice remain open.

### Verifiable global period obstruction

For a global-real-potential conclusion, a closed characteristic one-form `omega` must have zero period on every loop if `omega=df`.  A nonzero period therefore obstructs a global real-valued first integral, although `ker omega` may still be an exactly integrable foliation.  The finite triangle model in `QFUSAffineCodimTwo.lean` proves that exact edge increments telescope to zero period, that nonzero period forbids a global vertex potential, and that the period is invariant under adding a potential coboundary.

This obstruction is intentionally attached only to **global exactness**.  Bott characteristic classes remain the appropriate obstruction family for existence of a foliation in a fixed normal-bundle class; holonomy remains attached to leaf/product stability.

### Global non-affine instance: finite Fourier graph on the flat torus

`QFUSFourierTorus.lean` instantiates a rank-two, codimension-two graph distribution on the flat four-torus with a finite `2*pi`-periodic normal coefficient. It proves global periodicity and exhibits a nonconstant first-cosine model. In Parseval-normalized coordinates, its Levi energy is

```text
sum_(n>=1) n^2 (|a_n|^2 + |b_n|^2).
```

After the harmonic/period mode is fixed to zero, the first-frequency gap gives the positive theorem `distance_sq <= normalized_Levi_sq(1)`. Without that slice, a nonzero pure harmonic mode has zero Levi defect and positive anchored distance, so no coercivity constant can exist at any scale. The complete statement and interpretation are in `FOURIER_TORUS.md`.

This Fourier result does not exceed the identified homotopy/Hodge and least-squares prior art; it is the diagonal finite-dimensional Poincare mechanism underlying it. Therefore the unrestricted general spectral-gap route is marked prior-art/open. It may be revisited only with a genuinely nonlinear higher-codimension estimate modulo geometric gauge and with harmonic and bundle kernels explicitly controlled.

### Nonlinear compact calibration: zero-winding circle graph on the flat three-torus

`QFUSNonlinearTorus.lean` studies the global periodic graph family

```text
X_epsilon = partial_x + cos(theta_epsilon(z)) partial_z,
Y_epsilon = partial_y + sin(theta_epsilon(z)) partial_z,
theta_epsilon(z) = epsilon sin(z).
```

The coefficient curve is genuinely nonlinear, not affine notation. Lean verifies the scalar chain rules used by the curve, proves that its Wronskian/Levi coefficient is exactly `epsilon cos(z)`, and proves that it is involutive exactly when `epsilon = 0`. The squared Levi budget `epsilon^2` is both a global upper bound and is attained at `z=0`. The real periodic phase lift fixes the winding class; a separately parameterized constant phase rotation is proved to preserve the Levi coefficient and the same correction constant. In the zero-phase slice, the global integrable correction `(1,0)` satisfies the pointwise estimate

```text
coefficient_distance_sq(z) <= 2 * epsilon^2,
```

where `epsilon^2` is the squared global Levi-amplitude budget on the fixed unit flat geometry. This is a compact, genuinely nonlinear M1 calibration with an explicit constant. It is still one fixed codimension-one family, so it neither proves a tame inverse for arbitrary nonlinear distributions nor exceeds the earlier homotopy/Hodge theory. Accordingly it does not unlock the bundle/cohomology or defect-measure stages.

### Frequency-amplitude trichotomy and route stop

`QFUSFrequencyAmplitude.lean` replaces the fixed phase by
`theta_(epsilon,n)(z)=epsilon sin(nz)`. It proves the exact Wronskian
`epsilon*n*cos(nz)`, its attained squared amplitude `(epsilon*n)^2`, the exact
coefficient correction `2(1-cos theta)`, and the wavelength-normalized identity
`n^-2 sup|Wr|^2=epsilon^2`. Three explicit zero-winding sequences have uniformly
vanishing coefficient corrections while their Levi amplitudes respectively
vanish, stay equal to one, or diverge.

The bounded critical sequence has the standard homogeneous oscillation defect:
`cos(nz)` converges weakly to zero while its squared density converges weak-* to
one half of Haar measure. This is already the elementary Fourier model behind
microlocal defect measures, not a new intrinsic geometric invariant. The N0
stop condition therefore fires: defect-measure compactness, bundle
globalization, and rigidity classification remain closed. The result is
retained only as the rigorous diagnostic separating channel-write amplitude
from frequency-weighted commutator exposure. See
`FREQUENCY_AMPLITUDE_TRICHOTOMY.md` for the topology and prior-art comparison.

### Exact order-sensitive nilpotent calibration

`QFUSOrderSensitiveBrackets.lean` uses the nilpotent generators
`A=[[0,1],[0,0]]` and `B=[[0,0],[1,0]]`. Because `A^2=B^2=0`, the steps
`I+hA` and `I+hB` are exact exponentials. Lean proves that schedules with the
same per-generator dwell and write magnitude differ by exactly `h^2[A,B]`,
that reversal changes the commutator sign, and that commuting generators make
the order invisible.

For the symmetric composition `(I+hA/2)(I+hB)(I+hA/2)`, the quadratic
antisymmetric coordinate vanishes exactly. Relative to the explicitly declared
symmetric second-order polynomial, the full residual is `(h^3/4)A`; no
asymptotic remainder is suppressed. These are ordinary BCH, step-2 signature,
and Strang-splitting identities. They sharpen the project diagnostic but do
not supply the nonstandard invariant required to open variable-rank N2. See
`ORDER_SENSITIVE_BRACKET_CALIBRATION.md`.

### Local gauge-fixed error-bound problem (QFUS-L)

Fix a bounded star-shaped domain `U` in `R^n`, a rank-k distribution with a uniformly orthonormal `C1,alpha` frame, bounded `C1,alpha` norm, and fixed domain geometry. Let the intrinsic Levi form be

```text
L_D : exterior_square D -> TU / D
L_D(X,Y) = [X,Y] mod D.
```

After imposing a slice for the `O(k)` frame gauge and ambient diffeomorphisms, ask whether a **linearized spectral-gap/transversality hypothesis** implies

```text
dist_C1(D, involutive distributions) <= C * norm(L_D)_C0,alpha ^ beta.
```

The spectral-gap hypothesis is essential: without an error bound for the nonlinear Frobenius map, compactness alone gives no rate. This is a proposed theorem target, not a Lean assertion. In codimension one it must be compared theorem-by-theorem with the existing homotopy/Hodge results before any novelty claim.

### Global obstruction-aware problem (QFUS-G)

Fix a compact bounded-geometry manifold, rank, bundle homotopy class, and quantitative atlas. Split the conclusion into:

- existence of an involutive distribution in that bundle class;
- quantitative distance to one;
- persistence of a selected compact leaf;
- global product/fibration structure;
- finite-time shadowing of horizontal trajectories.

Bott/Haefliger data belongs to existence; holonomy belongs to compact-leaf/product stability; dynamical growth belongs to long-time shadowing. No placeholder “global obstruction” is allowed.

## Dependency graph

```mermaid
flowchart TD
  D0[Intrinsic Levi form and metric scale] --> D1[Coordinate/frame invariance]
  D1 --> C1[Scaling tests]
  D1 --> L0[Gauge-fixed linearization]
  C1 --> H0[Bounded-geometry normalization]
  L0 --> SG[Spectral gap / transversality]
  H0 --> SG
  SG --> QL[Local quantitative error bound]
  B0[Fixed plane-bundle class] --> B1[Bott / Haefliger obstruction ledger]
  B1 --> GE[Global existence question]
  QL --> GE
  GE --> HS[Holonomy-specific stability hypotheses]
  HS --> LS[Leaf shadowing]
  CR[Contact and concentration families] --> SH[Sharpness or failure of uniform exponent]
  QL --> SH
```

## Atomic Lean theorem spine

`QFUSCounterexamples.lean` and `QFUSAffineCodimTwo.lean` prove only well-posed algebraic atoms:

1. the contact frame lies in the kernel of its defining one-form;
2. its affine Lie bracket is the normal vector `a partial_z`;
3. the frame is involutive exactly when `a = 0`;
4. z-scaling is invertible for `s != 0` and sends slope `a` to `s*a`;
5. arbitrarily small nonzero slope does not imply exact involutivity;
6. a zero-defect finite suspension can have nonidentity return map.
7. the codimension-two Levi norm is invariant under the complete orthogonal tensor gauge parameterization;
8. affine symmetrization is the exact best involutive correction in squared coefficient distance;
9. a nonzero cycle period obstructs a global potential and is invariant under coboundary gauge.

These theorems neither assert a manifold-level stability theorem nor replace the missing characteristic-class formalization.

## Next proof obligations

1. Keep N2 closed: the exact nilpotent order effect is completely determined by the ordinary step-2 signature/BCH commutator.
2. Reopen only after an independently motivated variable-rank projected-flow example produces information not determined by a standard rough-path signature or splitting expansion.
3. In the project, run paired equal-dwell schedules with reversed expert order and test the predicted signed endpoint change.
4. Record endpoint drift, signed commutator area, and numerical integration error separately; do not call one a proxy for another without evidence.
