# QT13 root-conditioned candidate versus Joannides–Le Gland 1999

2026-11-24. This is a model-assisted, source-specific comparison, not a
human review or determination of novelty or priority. The source actually
read is the authors' INRIA report RR-3675, local
`reference-evidence/Joannides_LeGland_INRIA_RR3675_1999.pdf` (repository path; [public author report](https://inria.hal.science/inria-00072997/file/RR-3675.pdf)), SHA-256
`19923b905eace52d33b3d27c4ee83efc7c27e187941dd0f4cc8c6261df6f3471`.
The candidate being compared is `QT13_NONPERIODIC_EXTENSION_AND_SCOPE_20261124.md`.
PDF page numbers below count the HAL cover. The 2002 journal article's full
text has **not** been obtained or verified to be identical to this report.

## Closest report statements and their exact scope

- Printed pp. 3–5 (PDF pp. 8–10) set a compact parameter domain and a
  constant-rank condition on the minimizer set. The report explicitly notes
  that full-rank isolated minima had been studied earlier, citing its [15]
  (Kutoyants–Vostrikova, 1995; listed at printed p. 13 / PDF p. 18). Remark
  3.3 discusses mixed component dimensions, but its main assumptions and
  statements use a single rank.
- Printed p. 6 (PDF p. 11) defines the limiting measure on the minimizer set
  using the prior, the inverse square root of the normal Fisher determinant,
  and a noise-dependent exponential. Theorem 4.1, printed p. 7 (PDF p. 12),
  gives convergence of random posterior measures **in observation-law
  probability**, under its assumptions and a positive prior.
- Printed p. 8 (PDF p. 13) completes the square: the normal coordinate has a
  Gaussian law whose mean depends on the observation-noise field and whose
  covariance is the inverse normal Fisher matrix. The report defines the
  joint projected-minimizer / scaled-normal-coordinate law there. Theorem 5.3
  on printed p. 9 (PDF p. 14), and Corollary 5.5 on printed p. 10 (PDF p. 15),
  establish joint and projected conclusions, again in observation-law
  probability. The report also treats continuous-time state dynamics and
  filtering (printed p. 3 / PDF p. 8), so it would be incorrect to say it has
  no dynamical context at all.

## Finite isolated-root localization: strong formal overlap

This section is an explicit **inference from the report's formulas**, not an
assertion that the report states the QT13 theorem verbatim. Select any finite
set of distinct roots `z` with `g'(z) != 0`. Place disjoint compact boxes
about `(z,1)`, entirely away from the sheet `y=0`, with the roots in their
interiors and no other zeros. Choose a continuous compactly supported prior
which agrees, up to one common normalizing factor, with the QTDS Gaussian
prior in smaller neighborhoods of those roots. For the finite chosen boxes,
compactness and a positive residual gap outside those smaller neighborhoods
allow the change from such a smooth cutoff to the literal hard box restriction
to be estimated separately; it is not an identity of priors.

Take the report's constant-in-time signal `m_t(theta)=F_g(theta)`, zero
signal at any chosen root, and `T=1`. At `(z,1)` the derivative is
`J_z=diag(g'(z),1)` and `I_z=J_z^T J_z`. All selected minima have full rank
2 and dimension zero. For the Gaussian prior, the normal Fisher factor in
its displayed limit gives the same relative root weight
`exp(-(z²+1)/2)/|g'(z)|` as QT13. If the common observation path is
`Y_t=epsilon W_t`, the formal normal Gaussian in the report has mean
`J_z^{-1} W_1` and covariance `(J_z^T J_z)^{-1}`. Its image under `J_z`
is `N(W_1,I_2)` for every chosen root. The report's random exponential
weight is `exp(|W_1|²/2)` for all these full-rank roots, so it cancels after
normalization: the root label and the image normal law factor conditionally
on `W_1`. At a formal zero path the image law is exactly standard `N(0,I_2)`.
The absolute determinant also removes the sign of `g'(z)`.

This calculation shows that **the local Gaussian image and inverse-Jacobian
weights themselves have strong standard prior-art overlap**, not a separately
established novel mechanism. To make it an application of the report, a
reader must verify its hypotheses for the chosen compact prior, justify the
hard-box and scaled nonlinear-image transfer, and respect its probabilistic
mode of convergence. The continuous-prior and finite-box modifications and
that transfer are not supplied merely by the formal algebra above. Most
crucially, the report's convergence in observation-law probability does not
by itself imply its conclusion at the *exact zero observation path*; that
path has probability zero under its observation model. A pathwise/uniform
argument, or the candidate's direct deterministic integral proof, is needed.

## Countably many roots and the mixed full posterior

The report's compactness assumption, together with its discussion of finitely
many connected components at printed p. 5 (PDF p. 10), is not the QT13
countable noncompact root union with Gaussian-prior tails. The latter needs
a summable majorant and control after normalization, such as the explicit
root-packing argument in the candidate. In the original unconditioned QTDS
model, the sheet and simple isolated roots also have different ranks, so
the whole zero set is not a literal instance of the report's single-rank
framework. Remark 3.3 already flags differing component dimensions and
minimum-rank dominance, so these observations must not be described as a
new general principle. They delimit what the displayed theorem alone proves;
they do not rule out other existing results or a different localization proof.

For a finite root selection, `P(T_epsilon,a=1)` is obtained from the second
coordinate of the scaled **first image** by the continuous-boundary event
`|F_2/epsilon| <= a`; for the stochastic formal analogue its value is
`P(|W_{1,2}+G_2|<=a)`, and at formal `W=0` it becomes `P(|G_2|<=a)`.
This identity is an elementary pushforward of a local Gaussian limit plus
the first-iterate map, not evidence by itself of a new probabilistic
phenomenon. QT13's exact conditioning on the whole physical root-box union,
rare `O(epsilon)` unconditioned probability, and its deterministic
first-iterate / time-zero distinction are the precise model-specific scope
to check for dynamical usefulness. The pages inspected do not identify this
specific discrete-map `T=1` event; that observation is **not** an exhaustive
literature search or proof of novelty. At finite epsilon on those boxes,
`T=0` is impossible for small epsilon, whereas a positive limiting `T=1`
probability may collapse to an atom at zero after time rescaling; weak
convergence alone does not establish convergence of finite-noise atoms.

## Recommendation for the manuscript decision

If the candidate is included, present it as an auxiliary, conditionally
formulated application/refinement for this explicit noncompact root union,
not as a discovery of Gaussian concentration around isolated regular roots.
Acknowledge the report's full-rank normal-coordinate precedent alongside its
other relevance, qualify its stochastic/compact scope and the inaccessible
2002 full text, and avoid any priority claim. The first-image and `T=1`
calculation is short once the local normal limit is obtained; it needs
independent human assessment of whether its added information merits the
additional proof and review burden in QTDS. Existing author disclosures on
related manuscripts and the existing requirement of actual independent
mathematical review remain open.
