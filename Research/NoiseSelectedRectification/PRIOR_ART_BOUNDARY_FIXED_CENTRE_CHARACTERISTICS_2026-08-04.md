# Prior-Art Boundary: Fixed-Centre OU Selection and Characteristic Promotion

Status: bounded theorem-level audit, 2026-08-04; updated after the fixed-centre Lean closure. This report is a prior-art gate, not a novelty opinion. A result not
located in the checked sources is marked `unresolved`; it is never called new for that reason alone.

## Audit protocol

Following the proof discipline recorded for this project, the proposed argument is split into atomic claims and each
claim is compared by **mathematical object, hypotheses, topology, and conclusion**. Similar terminology is not an
identity. Conversely, changing notation, choosing a radial example, or formalizing a standard analytic lemma does not
create an independent theorem. Counterexamples and stronger prior results take precedence over a positive narrative.

The objects under review are

```text
M(gamma_d, nu) = {T : T_# gamma_d = nu},
V_c(T)          = exact rectification after an OU refresh of (X, T(X)),
A(T)            = lim_(c downarrow 0) (V_c(T) - T) / c.
```

Three levels must remain separate:

1. **FC (fixed-centre):** identify the full, centred posterior quotient at the contracted centre
   `z_(c,t) = G_(c,t)(x_0)` as `t -> 1`, including every core, annular, and outside branch.
2. **CH (characteristic promotion):** replace the fixed centre by an actual characteristic of the posterior velocity,
   prove endpoint convergence, and only then study the `c downarrow 0` graph derivative.
3. **SEL (selection):** prove that products of the actual finite maps `V_(c_k)` converge in the last iterate to the
   Brenier representative, with a sharp schedule condition and a matching obstruction.

## Claim boundary matrix

| Project atom | Closest checked primary result | Boundary decision |
|---|---|---|
| Existence and uniqueness of the static convex-gradient representative in a pushforward fibre | Brenier's polar factorization theorem | `covered`; cite, do not reprove or advertise as Flow Theory novelty. |
| Conditional velocity `b_t(x)=E[dot X_t | X_t=x]` transports the chosen interpolation marginals | Lipman et al., Theorem 1; Albergo--Boffi--Vanden-Eijnden, Theorem 6 | `covered`; this is infrastructure, not the FC or CH theorem. |
| Gaussian refresh, Mehler kernel, Tweedie/score identity, and fixed-window approximate-identity limit | Classical OU analysis; Hertrich--Chambolle--Delon, Corollary 7 | `covered`; the new Lean fixed-window limit is certification of a standard atom. |
| Full multibranch centred quotient for the project's contracted radial centre | No checked source gives this exact branch-complete quotient | `project theorem proved, novelty unresolved`; `RadialTwistFullFixedCentreLimit.lean` closes the exact fixed-centre statement, but this remains a specialized analytic proposition rather than a headline selection theorem. |
| Abstract passage from integrable velocity error to endpoint ODE error | DiPerna--Lions/Ambrosio regular-flow theory and standard ODE stability | `covered` conditionally; novelty cannot be assigned to the implication itself. |
| A common `L1` envelope for the singular OU posterior field along its own moving characteristics, uniform through `t -> 1` and then `c -> 0` | Not established by the checked regular-flow or flow-matching theorems | `unresolved`; this is the strongest defensible CH boundary. |
| Smoothed rectification preserves marginals, makes iterates rectifiable, and has a best-iterate loss bound | Hertrich--Chambolle--Delon, Example 16 and Theorem 18 | `covered`; these exact conclusions must be imported. |
| Vanishing rectification loss, gradient velocity, or straightness implies optimal transport | Explicitly refuted by Hertrich--Chambolle--Delon counterexamples | `false` without substantially stronger hypotheses. |
| Continuous constrained cost descent and critical omega-limit statements | Angenent--Haker--Tannenbaum; Modin | `covered` at that level; an exact operator-identity comparison is still required. |
| Gaussian finite-dimensional vertical flow converges to the polar factor | Jansson--Modin, Theorems 1--2 | `covered`; a Gaussian polar endpoint is not an independent result. |
| Noise/entropy regularization selects OT in a zero-noise limit | Schrödinger-bridge and entropic-OT literature | `covered` for those different optimization problems; it is a serious collision, not an identity with `V_c`. |
| Actual nonstationary products `V_(c_(n-1)) ... V_(c_0)T` have a sharp accumulated-noise last-iterate selection law | Not established by the checked sources | `unresolved`; only the exact finite operator, schedule, topology, and converse obstruction could distinguish this claim. |

## 1. The static target and constrained-flow narrative are prior

[Brenier (1991)](https://doi.org/10.1002/cpa.3160440402) proves the unique polar factorization/monotone
rearrangement under the paper's hypotheses. Therefore the fibre `M(gamma_d,nu)`, its convex-gradient representative,
and the static target are prior structure.

[Angenent--Haker--Tannenbaum](https://doi.org/10.1137/S0036141002410927) already construct flows on fixed-marginal
couplings, prove a transport-cost dissipation identity, global existence for their regularized flow, and critical
omega-limit conclusions. Their projected force and selectable smoothing operator are not automatically the OU
posterior generator. In fact, their product coupling supplies a warning that constrained descent can have nonoptimal
stationary points.

[Modin](https://arxiv.org/abs/1601.01875) formulates the fixed-pushforward fibre geometrically and proposes its vertical
gradient flow. [Jansson--Modin](https://www.aimsciences.org/article/doi/10.3934/jcd.2023008) prove global convergence of
the corresponding finite-dimensional Gaussian matrix flow. Consequently, a claim based only on “flow within a fibre
toward the polar factor” is already too broad. Before presenting an OU generator as independent, the project must
compare its complete principal symbol, pressure equation, mobility, null space, and operator domain with AHT and
Modin. A posteriori choosing a metric that makes the computed vector field a gradient is not a distinction.

## 2. FC contains standard atoms and one exact unresolved assembly

[Flow Matching](https://arxiv.org/abs/2210.02747) and
[Stochastic Interpolants](https://arxiv.org/abs/2303.08797) establish the conditional-velocity construction used to
transport interpolation marginals. Hertrich--Chambolle--Delon, Proposition 6, also identifies a potential-constrained
velocity as an `L2` projection/minimal-norm solution for a **fixed marginal path**; it explicitly does not optimize the
path and therefore does not imply optimal transport.

For an independent Gaussian source, their Corollary 7 gives the score/Tweedie form of the velocity. Thus the Mehler
kernel, positivity of the convolved density, Gaussian rescaling, fixed-window dominated convergence, and local
posterior concentration are known analytic infrastructure. They should remain internal lemmas. The formal theorem
`RadialTwistFixedWindowPosteriorLimit.lean` certifies such an atom but should not carry a novelty claim.

The exact surviving FC question is narrower:

> At `z_(c,t)=G_(c,t)(x_0)`, does the **full centred numerator**, divided by the **full posterior denominator**, converge
> with every local, annular, caustic, and outside source branch retained, under assumptions stated independently of a
> preferred inverse branch?

No checked source found in this audit proves this project-specific quotient. The project subsequently closed it in
`RadialTwistFullFixedCentreLimit.lean`, using a branch-complete centred quotient and the fixed-radius-then-noise limit.
This is not enough to call it new: it resembles a careful
Laplace/approximate-identity argument. Its possible value is that the nonlinear radial map has competing preimages, so
a single-inverse posterior formula is false and a branch-complete estimate is genuinely required. The theorem should
therefore be stated as a specialized analytic proposition, with a positive-mass counterexample to every omitted-branch
formula and an explicit remainder rate. Only after a citation-graph search for multibranch small-noise posterior
asymptotics could its novelty status be reconsidered.

## 3. CH is not generic ODE stability

The characteristic step must not be promoted by citing only a fixed-centre limit. The actual field is evaluated at a
moving point determined by that same field. [DiPerna--Lions](https://doi.org/10.1007/BF01393835),
[Ambrosio](https://doi.org/10.1007/s00222-004-0367-2), and
[Ambrosio--Figalli](https://arxiv.org/abs/0803.1359) provide existence, uniqueness, compression, and stability results
for regular Lagrangian flows under precise Sobolev/BV, divergence, and integrability assumptions. In the Gaussian
setting, Ambrosio--Figalli Theorem 1.2 and Theorem 4.10 are especially close infrastructure. Abstract superposition is
also prior; see [Ambrosio--Trevisan](https://arxiv.org/abs/1402.4788) and
[Stepanov--Trevisan](https://arxiv.org/abs/1512.05109).

Those results do not prove that the project's singular conditional quotient satisfies their hypotheses uniformly near
the terminal time. The defensible CH problem is therefore to prove, for the **actual** posterior field:

1. a locally uniform FC estimate on a tube around a reference trajectory, not merely at one point;
2. existence/uniqueness or an explicitly selected regular characteristic with a compression estimate;
3. a common time-integrable envelope for the velocity defect on that tube;
4. invariance of the tube up to the endpoint; and
5. endpoint convergence before interchanging the `t -> 1` and `c -> 0` limits.

The standard Grönwall/Bochner implication should be cited. The possible independent content is verification of these
hypotheses for this exact OU posterior field without global invertibility and despite multibranch concentration.

## 4. SEL must begin after Theorem 18, not before it

[Hertrich--Chambolle--Delon](https://arxiv.org/abs/2505.19712) is the closest checked collision. Their Example 16 uses
Gaussian smoothing of the source coupling. Theorem 18 proves that the smoothed rectification iterates preserve the
marginals, are rectifiable, and satisfy a best-iterate loss estimate of order `1/K` plus the average smoothing level.
The paper explicitly leaves convergence of the smoothed couplings to optimal transport open. Its counterexamples show
that a potential velocity, zero rectification loss, or arbitrarily small loss does not by itself identify OT.

Therefore a legitimate SEL theorem cannot be “noise makes rectification converge.” It would have to state all of:

- the exact deterministic update `V_c` used here, not a generic noisy interpolation;
- a named state space and convergence topology;
- last-iterate rather than best-iterate convergence;
- a strict identification of every attainable stationary/omega-limit point;
- a sufficient schedule, for example through accumulated noise, with quantified finite-step error; and
- a matching obstruction or necessity result when the noise budget is finite.

The operator must also be distinguished from Qiang Liu's
[cost-specific rectified flow](https://arxiv.org/abs/2209.14577), whose objective and update are designed for a chosen
convex cost.

## 5. “Noise selects OT” is not by itself an independent principle

The Schrödinger problem supplies a mature noise-selection theory.
[Léonard's large-deviation paper](https://arxiv.org/abs/0710.1461) gives a Gamma-convergence route from normalized
relative entropy to optimal transport, and his
[Schrödinger-to-Monge--Kantorovich analysis](https://leonard.perso.math.cnrs.fr/papers/2012-Leonard-From%20the%20Schroedinger%20problem%20to%20the%20Monge-Kantorovich%20problem.pdf)
proves convergence of entropic values and optimal cluster points under stated hypotheses.
[Mikami--Thieullen](https://doi.org/10.1137/050631264) obtain OT through a vanishing-viscosity stochastic-control
formulation. [Chen--Georgiou--Pavon](https://arxiv.org/abs/1412.4430) treat OT with prior as a zero-noise Schrödinger
bridge. [Diffusion Schrödinger Bridge Matching](https://proceedings.neurips.cc/paper_files/paper/2023/hash/c428adf74782c2092d254329b6b02482-Abstract-Conference.html)
iteratively fits the finite-noise Schrödinger bridge.

These works do **not** automatically subsume `V_c`: their finite-noise endpoint is the optimizer of an entropy-regularized
path/coupling problem, whereas `V_c` is exact deterministic rectification after refreshing one endpoint. But this
difference must be proved, not asserted. A minimum nonidentity test is to compute both updates on the same nontrivial
Gaussian or Gaussian-mixture example and show where their finite-noise coupling, generator, or stationary set differs.
If they coincide after a change of variables, the project must import the stronger Schrödinger result.

Generic viscosity/Tikhonov selection is also prior. Moudafi's
[viscosity approximation](https://doi.org/10.1006/jmaa.1999.6615) selects a particular fixed point of a nonexpansive
mapping, while [Cominetti--Peypouquet--Sorin](https://doi.org/10.1016/j.jde.2008.08.007) prove strong minimum-norm
selection for maximal-monotone evolution with vanishing Tikhonov regularization and give a counterexample when the
needed variation condition fails. These theorems become relevant only after the OU update is proved nonexpansive or
its generator maximal monotone in a specified Hilbert geometry. Until then, invoking “viscosity selection” skips the
main theorem.

## Minimal theorem that survives this audit

The next theorem should be deliberately narrower than global polar selection:

> **Radial multibranch characteristic theorem (candidate).** For a stated radial-twist class and fixed `c>0`, the full
> centred OU posterior quotient converges locally uniformly in a tube around the contracted reference curve; the
> associated characteristic remains in that tube and has a common integrable endpoint envelope; hence its endpoint
> converges to the exact rectified endpoint. Every contribution from outside the controlled inverse branch is retained
> and quantitatively bounded.

This theorem would combine FC and CH without claiming Brenier selection. Its proof obligations are:

1. `[proved]` assemble the separated denominator and centred-numerator estimates into one exact quotient;
2. replace pointwise convergence by a tube-uniform modulus;
3. prove the characteristic does not leave the tube;
4. verify the common `L1` envelope used by the endpoint-stability lemma; and
5. expose all null sets, parameter dependencies, and order of limits.

Only after this theorem is complete should the project define `A(T)` on a named tangent domain and compare the entire
operator with AHT/Modin. Only after the generator identity gate should it attempt a global SEL theorem.

## Duplicate-proof avoidance rules

1. Import Brenier uniqueness and polar factorization; do not reprove the static target.
2. Import conditional-velocity aggregation; prove only the project-specific full quotient and its uniform estimates.
3. Treat Mehler/Tweedie, Gaussian tail bounds, fixed-window DCT, and abstract ODE stability as supporting lemmas.
4. Start any noisy-rectification theorem strictly after Hertrich--Chambolle--Delon Theorem 18.
5. Do not infer OT from gradient form, straightness, or small loss; the checked counterexamples forbid it.
6. Compare operators, not metaphors: domain, topology, mobility, pressure, null space, stationary set, and finite update.
7. Separate finite-noise nonidentity from zero-noise convergence when comparing with Schrödinger bridges.
8. Never use a theorem that depends on maximal monotonicity, nonexpansiveness, compression, or bounded variation until
   that hypothesis is proved for the exact project object.

## Adversarial verdict

The strongest skeptical interpretation is that FC is a specialized Laplace-method calculation, CH is standard ODE/RLF
stability after difficult estimates, and SEL is either Hertrich's open convergence question or an instance of existing
Schrödinger/viscosity selection. The project defeats that interpretation only by deriving an exact OU finite-update or
generator feature absent from all three neighboring theories and proving a theorem that depends essentially on it.

At present, the responsible boundary is:

- **known:** static polar target, conditional velocities, OU/Tweedie infrastructure, regular-flow stability, generic
  constrained descent, Gaussian vertical-flow convergence, entropic zero-noise selection, and Theorem 18's smoothed
  best-iterate guarantees;
- **project theorem proved, novelty unresolved:** the branch-complete fixed-centre quotient;
- **unresolved but concrete:** a tube-uniform tracking estimate and common characteristic-level endpoint envelope for
  the exact OU posterior field;
- **open and collision-prone:** last-iterate Brenier selection and a sharp schedule law for products of `V_c`.

This audit found no basis for a “top-four mathematics” claim. It does identify a rigorous next theorem and the exact
prior results that must be cited rather than rediscovered.

## Primary sources

- Y. Brenier, [*Polar Factorization and Monotone Rearrangement of Vector-Valued Functions*](https://doi.org/10.1002/cpa.3160440402), 1991.
- S. Angenent, S. Haker, A. Tannenbaum, [*Minimizing Flows for the Monge--Kantorovich Problem*](https://doi.org/10.1137/S0036141002410927), 2003.
- K. Modin, [*Geometry of Matrix Decompositions Seen Through Optimal Transport and Information Geometry*](https://arxiv.org/abs/1601.01875), 2017.
- E. Jansson, K. Modin, [*Convergence of the Vertical Gradient Flow for the Gaussian Monge Problem*](https://www.aimsciences.org/article/doi/10.3934/jcd.2023008), 2024.
- Y. Lipman et al., [*Flow Matching for Generative Modeling*](https://arxiv.org/abs/2210.02747), 2022/2023.
- M. Albergo, N. Boffi, E. Vanden-Eijnden, [*Stochastic Interpolants: A Unifying Framework for Flows and Diffusions*](https://arxiv.org/abs/2303.08797), 2023/2025.
- J. Hertrich, A. Chambolle, J. Delon, [*On the Relation between Rectified Flows and Optimal Transport*](https://arxiv.org/abs/2505.19712), 2025.
- Q. Liu, [*Rectified Flow: A Marginal Preserving Approach to Optimal Transport*](https://arxiv.org/abs/2209.14577), 2022.
- C. Leonard, [*A Large Deviation Approach to Optimal Transport*](https://arxiv.org/abs/0710.1461), 2007/2012.
- T. Mikami, M. Thieullen, [*Duality Theorem for the Stochastic Optimal Control Problem*](https://doi.org/10.1137/050631264), 2006.
- Y. Chen, T. Georgiou, M. Pavon, [*Optimal Transport over a Linear Dynamical System*](https://arxiv.org/abs/1412.4430), 2014/2017.
- Y. Shi, V. De Bortoli, A. Campbell, A. Doucet, [*Diffusion Schrodinger Bridge Matching*](https://proceedings.neurips.cc/paper_files/paper/2023/hash/c428adf74782c2092d254329b6b02482-Abstract-Conference.html), 2023.
- L. Ambrosio, A. Figalli, [*On Flows Associated to Sobolev Vector Fields in Wiener Spaces*](https://arxiv.org/abs/0803.1359), 2008.
- L. Ambrosio, D. Trevisan, [*Well-Posedness of Lagrangian Flows and Continuity Equations in Metric Measure Spaces*](https://arxiv.org/abs/1402.4788), 2014.
- R. Cominetti, J. Peypouquet, S. Sorin, [*Strong Asymptotic Convergence of Evolution Equations Governed by Maximal Monotone Operators with Tikhonov Regularization*](https://doi.org/10.1016/j.jde.2008.08.007), 2008.

Search scope: author-hosted manuscripts, official journal/proceedings pages, and arXiv records available through
2026-08-04. The search was not an exhaustive citation-graph or unpublished-manuscript review.
