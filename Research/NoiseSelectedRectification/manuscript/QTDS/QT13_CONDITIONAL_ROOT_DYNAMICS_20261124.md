# QT13: conditional root-label and forward-dynamics candidate

2026-11-24. This is a model-assisted mathematical candidate and overlap
assessment, not independent human proof review or a claim of established
literature priority. It has not been inserted in the working manuscript or
verified in the frozen Lean companion.

## Exact sources and overlap

The second-stage `manuscript/second_stage_periodic/profile_class_core.tex`
uses the *same* map `F_g(x,y)=(y g(x),y(y-1))`, Gaussian prior and
`exp(-|F_g|^2/(2 eps^2))` likelihood as the QTDS working draft. Its periodic
simple-root class assumes `C^3`, period `P>0`, a finite nonempty complete
root catalogue modulo `P`, and uniform nonzero derivative at each root.
For a common fixed `rho<1/4`, it uses the literal disjoint boxes
`C_z={|x-z|<rho, |y-1|<rho}`, `z` in the full periodic root set, and their
union `I_rho`. Its conditional corollary proves the physical weak atomic
limit and root-label `ell^1` convergence with weights proportional to
`exp(-(z^2+1)/2)/|g'(z)|`. The supporting Lean record is
`todo/N3_PROFILE_ROOT_UNION_CONDITIONAL_ATOMIC_LAW_EVIDENCE_20260927.md`;
its scope is the *literal physical root union*, not the canonical selected
atlas, ambient total variation to atoms, or an unconditioned atomic law.

The present QTDS draft instead proves `O(eps^2)` unnormalized mass and
`O(eps)` full-posterior probability for the isolated-root union, and its
`cor:finite-time-forward-selection` is an unscaled, unconditioned forward
limit carried by the sheet. Its main noise-scale trajectory limit starts from
the full-posterior selected normal law `H_g`. Neither inspected draft states
the joint rare-root, scaled first-image law and its forward consequence
below. The inputs are overlapping; the proposed *conditional forward*
conclusion is distinct from both the existing second-stage label theorem and
the unconditioned QTDS trajectory theorem. This comparison is limited to
these project files and is not a claim of external novelty.

## Candidate result and derivation

Work under the periodic class above and its common disjoint-box radius; let
`Q_eps` be the posterior conditioned on `I_rho`, and `Z_eps` the unique
root-label of the occupied box. These boxes lie entirely inside the basin
because `1-rho<y<1+rho` and `rho<1/4`. Put

`a_z=exp(-(z^2+1)/2)/|g'(z)|`, `A=sum_z a_z`, `w_z=a_z/A`.

A direct refinement of the second-stage proof gives, on the product of the
countable discrete root-label space with `R^2`,

`(Z_eps, F_g(X_0,Y_0)/eps) => (Z, (G_1,G_2))`,

where `P(Z=z)=w_z` and `G_1,G_2` are independent standard normals,
independent of `Z`. This is a weak joint limit; it is not ambient total
variation to atoms or an unconditional law. At a fixed root set
`x=z+eps v, y=1+eps w`. The scaled residual tends to `(g'(z)v,w)`; the
likelihood tends to `exp(-((g'(z)v)^2+w^2)/2)`, the Gaussian prior tends to
its value at `(z,1)`, and the Jacobian is `eps^2`. The fixed-cell dominating
Gaussian bound and the existing summable root-family majorant permit both
cellwise dominated convergence and countable exchange. The transform
`(v,w) -> (g'(z)v,w)` has absolute determinant `|g'(z)|`; the sign of
`g'(z)` has no effect on the resulting standard Gaussian. Division by the
positive second-stage root-union mass gives the displayed factorization.
A complete manuscript proof must explicitly write these weighted-test
bounds and justify countable tightness; the existing atomic-label theorem
alone does not prove the scaled joint claim.

For integer `N_eps -> infinity` with `N_eps eps^2 -> tau` in `[0,infinity)`
and fixed parity of `N_eps`, apply the working draft's uniform
`thm:parabolic-crossover` to the state after the first iterate. Periodicity
implies `g` is bounded. Joint tightness of the scaled first image and compact
truncation give

`(Z_eps, F_g^{N_eps}(X_0,Y_0)/eps) =>`
`(Z, (-1)^(N_eps-1) G_2/sqrt(1+2 tau G_2^2) * (-g(0),1))`.

The parity on the right is the fixed parity of the subsequence, and
`(N_eps-1) eps^2 -> tau`. The root label is independent of the limiting
path amplitude. Uniformity in all first-image fibre coordinates is supplied
by the already stated crossover, not by an extra assumption on the root
label. Fixed `N=1` gives the two-dimensional Gaussian first-image result;
the displayed parabolic formula requires `N_eps -> infinity` and must not
be asserted for arbitrary fixed `N`.

An even more concrete first-entry consequence follows for fixed `a>0` and
`T_eps,a=inf{n>=0: |pi(F_g^n(X_0,Y_0))|<=a eps}`. On the root boxes,
`T_eps,a>=1` for all sufficiently small `eps`. After the first step the
base coordinate is `eps B_eps`, with `B_eps => G_2`; the existing uniform
scalar crossing estimate and continuity of the threshold law give jointly
`(Z_eps, eps^2 T_eps,a) => (Z,h_a(G_2))`, where
`h_a(b)=0` for `|b|<=a` and `(a^(-2)-b^(-2))/2` otherwise. In particular,
`Q_eps(T_eps,a=1) -> P(|G_2|<=a)` by the normal boundary's zero mass, whereas
`Q_eps(T_eps,a=0)=0` for small `eps`. Thus the zero atom of the *scaled*
limiting entrance time comes from one or more steps on the `o(eps^-2)` time scale, not a finite-noise time-zero event. Weak convergence alone does not
prove any atom convergence. The exact event `T=1` does provide the stated
stronger probability limit.

## Editorial decision for QTDS sprint

The additional first-image result and first-entry distinction provide a
specific forward-dynamical increment, unlike repeating the existing atomic
root-label corollary. A short conditional corollary with the physical-box
hypotheses, the joint Gaussian proof, and at most one of the path or entrance
consequences is a viable candidate if there is enough time for full proof
review and consistency updates to the abstract, narrative, cover letter and
Lean coverage language as appropriate. It is not a further required main
theorem and must not displace the chosen parameter-window theorem. If the
fixed review/sprint gate cannot accommodate that audit, retain this result as
an internal candidate and apply QT13's existing figure/evidence fallback;
do not silently describe it as proved in the submitted paper. In either case
acknowledge the existing second-stage evidence and disclose any actual
related manuscript or submission status after author confirmation.
