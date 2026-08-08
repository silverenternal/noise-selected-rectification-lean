# O0 kill cards for the two nonselected routes

**Status: research statements only.** P1 is provisionally selected because it
has a concrete posterior-law target. These cards prevent C2/C3 from being
reintroduced later as slogans without a theorem, a rate, and a comparison
test.

## C2: dependent Gaussian self-coupling regularity

Let X and W be independent standard planar Gaussians. Let T_theta preserve
the Gaussian law and be a smooth radial phase map, and define

    X_c = sqrt(1-c) X + sqrt(c) W,
    Z_(c,t) = (1-t) X_c + t T_theta(X),
    b_(c,t)(z) = E[d/dt Z_(c,t) | Z_(c,t)=z].

The proposed theorem would need a class Theta of phase functions, constants
alpha>0 and C>0, and an explicit compact preterminal region U such that:

1. each c>0 has an everywhere finite, locally smooth b_(c,t);
2. a member theta in Theta has a real full-branch posterior field satisfying
   sup_U |D_z b_(c,t)| >= C c^(-alpha) along c down to zero; and
3. a subclass with a stated no-caustic condition has a matching upper bound,
   or the lower rate is shown sharp on Theta.

The rate must be derived from the full conditional quotient and all source
branches. A coordinate derivative, a caustic in the interpolation map, or a
statement about endpoint marginals is not a C2 theorem.

**Prior-art kill test.** Rectified flow already has arbitrary-coupling
marginal preservation, while known Gaussian-interpolation and statistical
regularity results cover their particular constructions or impose independent
couplings. C2 survives only if its dependent-coupling rate is not implied by
those hypotheses and persists on a nontrivial phase-map class. Otherwise it is
a witness/example, not a paper.

## C3: regular Lagrangian-flow threshold

For the same exact b_(c,t), the candidate theorem is a classification over a
stated radial phase family:

    either the Ambrosio--Figalli Gaussian Sobolev, divergence, and compression
    hypotheses hold on every [0,T], T<1, with explicit parameter dependence;
    or a named necessary hypothesis fails by a quantified, field-specific
    mechanism.

A positive branch must identify the resulting regular Lagrangian flow with
the already selected dynamic plan. A negative branch must use the actual
posterior field rather than an unrelated rough vector field. Either branch
needs a sharp parameter boundary separating the two regimes.

**Prior-art kill test.** Checking an existing RLF criterion for one smooth
positive-refresh field is covered mathematics. C3 is retained only if a sharp
radial multibranch threshold changes the applicable RLF conclusion. It is not
selected before P1 because neither the global derivative/divergence estimates
nor a candidate sharp boundary currently exist.

## O0 decision

- P1 is the only route allowed to receive new theorem-expansion work.
- C2 remains a fallback only after a quantitative rate is independently
  derived.
- C3 remains downstream support unless it develops its own sharp threshold.
- No result on these cards licenses a claim about OU selection, Brenier maps,
  neural networks, or pharmacological performance.
