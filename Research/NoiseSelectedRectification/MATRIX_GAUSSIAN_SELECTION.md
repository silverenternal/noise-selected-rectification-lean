# Matrix Gaussian Spectral Selection

## Verdict

The unrestricted claim for an arbitrary nonnormal cross-covariance is the
wrong invariant statement.  The exact first rectification sends every
nondegenerate centered Gaussian coupling with standard Gaussian marginals to
a deterministic orthogonal endpoint.  From the second step onward, smoothing
and rectification stay in the real orthogonal spectral algebra.  The genuine
matrix problem therefore splits into `+1`, `-1`, and planar rotation blocks;
it does not require a fictitious simultaneous diagonalization of the original
nonnormal covariance.

On this invariant spectral class the following full-sequence theorem is now
proved, with its scalar analytic core checked in Lean:

> Let `Q_0` be an orthogonal endpoint and let `c_k` lie in `(0,1)`.  Smooth the
> source by `sqrt(1-c_k) Z_0 + sqrt(c_k) W`, then apply exact Gaussian
> rectification.  If every tail has unbounded noise mass (in particular, if
> `sum c_k = infinity`), every nontrivial principal rotation angle converges
> to zero.  Hence the endpoint maps converge spectrally to the identity, the
> Brenier map between equal standard Gaussian marginals.

This is a restricted Gaussian theorem, not a theorem for arbitrary couplings.

## Exact one-step ODE

For a jointly Gaussian pair `(X_0,X_1)` with standard marginals and
cross-covariance `C = E[X_1 X_0^T]`, put

```text
X_t = (1-t) X_0 + t X_1,
Sigma_t = ((1-t)^2+t^2) I + t(1-t)(C+C^T),
D_t = E[(X_1-X_0)X_t^T]
    = (2t-1) I + (1-t)C - t C^T.
```

Gaussian conditioning gives the exact linear velocity

```text
v_t(x) = D_t Sigma_t^{-1} x.
```

This is Hertrich--Chambolle--Delon Theorem 3, so it is an identity, not our
novelty claim.  It also shows why treating arbitrary `C` as commuting is
invalid: the skew part `(C-C^T)/2` need not commute with `Sigma_t`.

If `F` is the terminal fundamental matrix, exact marginal preservation gives
`F F^T = I`; thus `F` is orthogonal.  The next smoothing step has
cross-covariance `rF`, where `r=sqrt(1-c)`.  Real orthogonal canonical form
then decomposes `F` into:

- `+1` blocks, fixed by rectification;
- `-1` blocks, sent to `+1` by any positive smoothing;
- two-dimensional rotations `R_theta`, `0<theta<pi`.

On a rotation block, all ODE coefficients lie in `span{I,J}` and commute.  The
terminal rotation angle is exactly

```text
phi_r(theta)
  = integral_0^1 r sin(theta) /
      ((1-t)^2 + 2r cos(theta)t(1-t) + t^2) dt
  = r sin(theta) arccos(r cos(theta)) /
      sqrt(1-r^2 cos(theta)^2).
```

`GaussianPlanarMatrixODE.lean` now proves the covariance scalarization,
velocity decomposition, commutation of time slices, the explicit entrywise
fundamental-matrix ODE, and the terminal identity `F(1)=R_(phi_r(theta))`.
`GaussianAngle.lean` proves the integral identity and
`0 < phi_r(theta) < theta` on the full open domain.  Gaussian conditioning
itself remains the named prior-theorem boundary; it is not encoded as a Lean
axiom.

## Quantitative schedule mechanism

Write `V_r(t)` for the interpolation variance and
`b(t)=(1-t)^2+t^2`.  Direct subtraction gives

```text
K_1(t)-K_r(t)
  = (1-r) sin(theta) b(t) / (V_1(t)V_r(t)).
```

For `t in [0,1]`, `b(t)>=1/2`, while `0<V_1(t),V_r(t)<=1`.  Therefore

```text
theta - phi_r(theta) >= (1-r) sin(theta)/2.
```

Because `1-sqrt(1-c) >= c/2`, the physical-noise form is

```text
theta - phi_{sqrt(1-c)}(theta) >= c sin(theta)/4.       (1)
```

This estimate is new relative to the best-iterate loss bound in the cited
smoothed-rectification paper.  If an angle orbit were trapped above
`epsilon>0`, concavity of sine supplies a positive lower bound for `sin(theta)`
between `epsilon` and its initial angle.  Summing (1) would spend infinite
angle under unbounded tail noise mass, contradicting nonnegativity.  Antitone
convergence then forces the full sequence to zero.

`GaussianScheduleSelection.lean` formalizes exactly this argument and its
finite spectral product.  No rate is claimed without a quantitative lower
bound on cumulative tail mass.

## Sharp negative side

Nonsummability cannot be dropped.  At every `theta in (0,pi)`, continuity at
zero noise proves that, for arbitrary positive bounds `eta` and `epsilon`, one
can choose `0<c<eta` with

```text
0 < theta - phi_{sqrt(1-c)}(theta) < epsilon.
```

Choose recursively `eta_k=2^(-k-2)` and
`epsilon_k=theta_0*2^(-k-3)`.  The resulting exact orbit has

```text
sum c_k <= 1/2,
sum (theta_k-theta_{k+1}) < theta_0/4,
theta_k > 3 theta_0/4.
```

Thus a strictly positive, summable smoothing schedule can retain a nonoptimal
rotation. `GaussianSummableObstruction.lean` now formalizes the dependent
choice construction, exact recurrence, geometric summability, and the uniform
bound `theta_k >= theta_0/2`.  The exported theorem is
`exists_summable_nonselecting_orbit`.

## Equality and scope

- `c=0`: every orthogonal block is fixed; no selection occurs.
- `theta=0`: the block is already Brenier and remains fixed.
- `theta=pi`: positive smoothing resolves the real `-1` block to `+1`; the
  scalar open-angle formula is not used at this singular endpoint.
- `0<c<1`, `0<theta<pi`: contraction is strict.
- Finite dimension: convergence is simultaneous over all finitely many
  rotation blocks.  No dimension-free operator-norm rate is claimed.

The prior-art identity audit is in `MATRIX_GAUSSIAN_PRIOR_ART.md`.  The result
does not yet justify a non-Gaussian stability theorem or an abstract
nonmonotone projection principle; those require a coercive quantity whose zero
set is classified beyond the orthogonal Gaussian spectral algebra.
