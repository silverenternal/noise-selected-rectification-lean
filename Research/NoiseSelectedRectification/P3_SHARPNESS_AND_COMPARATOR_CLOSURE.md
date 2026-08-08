# P3 closure: sharpness and theorem-level boundary

## Exact claim proved by this route

For every `PeriodicSimpleRootProfile` (g), define


	\[
	F_g(x,y)=(y g(x),y(y-1))
	\]

and use the actual Gaussian residual posterior


	\[
	\mu_{g,\varepsilon}(dz)=Z_{g,\varepsilon}^{-1}
	 e^{-\lVert z\rVert^2/2}e^{-\lVert F_g(z)\rVert^2/(2\varepsilon^2)},dz.
	\]

`P2_PERIODIC_PROFILE_BL_PROOF.md` proves that \(\mu_{g,\varepsilon}\)
converges in bounded-Lipschitz topology to the law on (y=0) with density


	\[
	q_g(s)=\frac{e^{-s^2/2}/\sqrt{1+g(s)^2}}
	 {\int_{\mathbb R}e^{-r^2/2}/\sqrt{1+g(r)^2}\,dr},
	\]

and that the total normalized isolated-cell mass is (O(\varepsilon)).
The theorem is about this explicit periodic class, not arbitrary clean fibres.

## What is sharp, and what is not

The global input doing real work is **derived Gaussian-weighted global
allocation**: finite roots modulo one period yield separated literal cells;
periodicity plus the Gaussian prior makes their translated contribution
summable; compactness of one period yields the physical exterior energy gap.
It is not an extra summability hypothesis in the theorem.

Remove that global control while retaining a smooth residual and locally
regular roots.  Let


	\[
	H(x)=e^{-x^2/2}\sin(\pi x),\qquad
	\varepsilon_N=e^{-N^2/2}/N^2.
	\]

Every (n\in\mathbb Z) is a regular zero, but


	\[
	\frac{(2\pi)^{-1/2}e^{-n^2/2}}{|H'(n)|}
	=\frac{(2\pi)^{-1/2}}{\pi}
	\]

is independent of (n).  Hence the local Gaussian coefficient exactly
cancels the prior tail.  The actual normalized posterior, with its genuine
finite-noise evidence retained, has mass tending to zero on every compact set
along \(\varepsilon_N\).  In particular the family is not tight, and therefore
cannot have a bounded-Lipschitz (equivalently weak, on this Polish state space)
probability-law limit along that sequence.

This is not a counterexample inside the periodic-profile class: it violates
the class's uniform periodic geometry.  It proves only the necessary warning
needed here: branchwise smoothness and nonzero local Jacobian alone cannot
replace a global allocation/tail mechanism.

Formal certificates:

- `P3PeriodicProfileSharpness.lean` checks smoothness, regularity of every
  integer root, and non-tightness of the actual posterior-measure sequence.
- `P1EscapingPosteriorMeasureTightness.lean` constructs the `withDensity`
  probability measures and proves the non-tightness statement.
- `P1_ESCAPING_POSTERIOR_COUNTEREXAMPLE.md` supplies the analytic window and
  evidence estimates.

## Theorem-by-theorem comparator boundary

| Comparator | What its cited result assumes or concludes | First non-overlap with this theorem |
| --- | --- | --- |
| Stuart (2010), Theorems 2.3 and 2.5 | A Bayesian inverse-problem baseline: a unique nonlinear solution, or a linear underdetermined Gaussian setting. | It does not resolve a noncompact sheet competing with countably many variable-codimension components. |
| L\'eger--Vialard (2023), Assumption 2.1 and main Laplace theorem | Local geometric Laplace expansion around a regular graph/manifold with tube and remainder controls. | The local normal coefficient is a baseline; the present issue is deriving literal countable allocation and normalized tightness. |
| Minea--P\u{a}lt\u{a}nea (2015), Theorem 1 | Scalar Laplace asymptotics for countably many maxima on a compact interval, including coefficient-tail analysis. | It has no ambient posterior law on a noncompact mixed-codimension fibre.  It is the closest warning that countability requires a tail proof. |
| Ievlev (2026), Assumptions 2.1/2.3 and Theorem 3.23 | A compact, finite stratification with an adapted normal-cell disintegration and limiting-model/tightness conditions supplied for the application. | Our class is noncompact with a countable isolated family; its periodic geometry derives cells, tail and exterior gap rather than assuming a finite supplied disintegration. |

The comparison is deliberately not a claim that no broader theorem exists.
It establishes the narrower, auditable statement needed for a submission:
the result is neither a compact finite-cell restatement nor a regular coarea
corollary, while its local coarea factor is not claimed as novel.  The detailed
source matrix, including uncertainty flags, remains in
`P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md`.
