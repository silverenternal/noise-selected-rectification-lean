# QFUS Prior-Art Identity Check

## Scope and verdict

The original “small Frobenius defect implies a nearby foliation” formulation is too broad to be a theorem. It mixes local integrability, approximation of a codistribution, global existence of a foliation, and stability of its leaves. The first two already have close predecessors in nonlinear control. The defensible frontier is a gauge-invariant, obstruction-aware, higher-codimension error-bound theorem, or a counterexample showing that no such uniform error bound exists.

The comparison below uses primary papers or publisher/author copies. For Hauser-Xu (1993), the publisher abstract and bibliographic record were verified, but the paywalled theorem text was unavailable; no unverified norm or exponent is attributed to it.

## Theorem-level comparison

| Source | Assumptions and regularity | Topology / global data | Conclusion | Proof mechanism | Relation to QFUS |
|---|---|---|---|---|---|
| Frobenius (classical) | Constant-rank smooth distribution; exact bracket closure | Local | Exact integral coordinates and leaves | Flow-box/commuting-frame construction | Rigidity endpoint only; no stability estimate |
| [Bott, *On topological obstructions to integrability* (ICM 1970)](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf) | Smooth codimension-q foliation | Global normal bundle | The rational Pontryagin ring of the normal bundle vanishes in degrees greater than 2q | Bott connection flat along leaves; Chern-Weil theory | Gives a concrete necessary obstruction. “All topological obstructions vanish” is not itself a usable hypothesis |
| [Hauser-Xu, *An Approximate Frobenius Theorem* (1993)](https://doi.org/10.1016/S1474-6670(17)49098-7) | Smooth nonsingular distribution near a prescribed manifold; order-rho conditions | Local around a manifold; transversality makes conditions necessary | Sufficient conditions for order-(rho-1) approximate integrability | Higher-order expansion for approximate feedback linearization | Closest title-level predecessor, but narrower and jet/order based; full norm/exponent identity remains unchecked |
| [Banaszuk-Hauser, *Approximate Feedback Linearization: A Homotopy Operator Approach* (SIAM JCO 1996)](https://doi.org/10.1137/S0363012994261306) | Smooth characteristic one-form on a compact contractible region; linear controllability for the control conclusion | Contractibility removes cohomology; chosen metric and homotopy center | Decomposes `omega = d(H omega) + H(d omega)`; normal-form perturbations depend continuously on the antiexact part and vanish with it | Homotopy operator, approximate integrating factors, normal-form estimates | Subsumes a substantial local codimension-one QFUS claim |
| [Banaszuk-Swiech-Hauser, *Higher Order Approximate Integrating Factors* (NOLCOS 1995)](https://doi.org/10.1016/S1474-6670(17)46841-8) | Nonintegrable one-form scaled by an approximate integrating factor; derivative order `2m` | Hodge/Sobolev problem on the working domain | Bounds the inexact part in `H^(2m)` and minimizes that bound with an order-`2m` least-squares factor | Hodge decomposition, elliptic PDE, Sobolev estimates | Already supplies derivative-sensitive quantitative control; QFUS cannot claim novelty from merely adding derivative norms |
| [Banaszuk-Swiech-Hauser, *Least-squares integration of one-dimensional codistributions* (MCSS 1996)](https://doi.org/10.1007/BF02551328) | One-dimensional codistribution; Sobolev regularity sufficient for the stated embeddings | Domain/boundary conditions enter the Hodge/PDE problem | Least-squares integrable approximation; Sobolev estimates yield uniform-distance control | Hodge decomposition, elliptic PDE, Sobolev embedding | Direct predecessor for quantitative L2-to-uniform approximation in codimension one |
| [Sluis-Banaszuk-Hauser-Murray, *A homotopy algorithm for approximating geometric distributions by integrable systems* (1996)](https://doi.org/10.1016/0167-6911(95)00006-2) | Smooth m-dimensional codistribution in Euclidean space | Approximation anchored on an m-dimensional submanifold | Constructs an integrable codistribution agreeing with the input on the anchor submanifold | Homotopy construction | Direct algorithmic predecessor in higher codimension; a new route needs a sharper global/error-bound statement |
| [Montanari-Morbidelli, *A Frobenius-type theorem for singular Lipschitz distributions* (2013)](https://doi.org/10.1016/j.jmaa.2012.10.040) | Locally Lipschitz spanning fields; a.e. quantitative finite-type bracket inclusion | Orbit topology; rank may vary | Orbits are connected C1,1 immersed submanifolds tangent to the distribution | Mollification, wedge-product differential estimates, commuting frames | Shows low-regularity exact integrability needs a quantitative spanning-family hypothesis; that hypothesis is not frame intrinsic in the singular case |
| [Delladio, *Involutivity ... at points of superdense tangency* (2024)](https://arxiv.org/abs/2407.09028) | C1 distribution and normal current | Measure-theoretic tangency sets | Involutivity at almost every superdensity point | Geometric measure theory and currents | Tangency obstruction, not a nearby-foliation theorem |
| [Alberti-Massaccesi-Merlo, *Frobenius theorem and fine structure of tangency sets...* (2025)](https://arxiv.org/abs/2506.03715) | C1 surface; non-involutive distribution; fractional Sobolev control | Local measure-theoretic statement | Tangency set is null above sharp regularity thresholds; counterexamples below | Fractional Sobolev estimates, rough Stokes, Lusin approximation | Establishes a sharp rough-regularity boundary orthogonal to uniform stability |
| [Eliashberg-Thurston, *Confoliations* (1998)](https://bookstore.ams.org/ULECT/13) and [Kazez-Roberts (2015)](https://arxiv.org/abs/1404.5919) | Oriented taut foliations on closed 3-manifolds, with stated smoothness/exception hypotheses | Global 3-manifold contact topology | Foliations can be approximated by positive and negative contact structures | Confoliation/contact-topological deformation | A scaled contact example is not automatically a “no nearby foliation” example |
| Reeb local stability and later refinements, e.g. [Lessa (2013)](https://arxiv.org/abs/1304.6204) | An already integrable foliation with a compact leaf and finite holonomy | Neighborhood of that leaf | Nearby leaves have controlled covering/local product structure | Holonomy cover and compact-leaf stability | Holonomy is compatible with foliations; it controls stability/trivialization, not Frobenius integrability |

## Identity-gate consequences

1. **Retire the generic local codimension-one novelty claim.** Homotopy/Hodge methods already provide exact-plus-error decompositions and quantitative control on contractible regions.
2. **Do not call holonomy an integrability obstruction.** Nontrivial holonomy occurs in exactly integrable foliations. It matters only after specifying product, compact-leaf, or shadowing conclusions.
3. **Use the intrinsic Levi form.** For a regular distribution `D`, the tensor `L_D(X,Y) = [X,Y] mod D` is frame independent. Raw bracket coefficients are inadmissible without an orthonormal metric/gauge and scale convention.
4. **Separate bundle existence from analytic correction.** Bott/Haefliger-type obstructions concern the normal bundle and classifying map; small local defect cannot erase them.
5. **Keep contact examples honest.** They show that arbitrarily small nonzero local defect does not imply exact involutivity and that raw coordinate coefficients are scale dependent. They do not by themselves disprove approximation by foliations.

## M0 exact-boundary audit (2026-08-03)

The identity gate was repeated against the theorem statements available from the primary or author-hosted sources, rather than against title-level similarity.

- [Banaszuk-Hauser (1996), author record and manuscript](https://repository.gatech.edu/entities/publication/d743cdfb-500c-473b-8dd7-d183bb7a14d3) treats a single-input nonlinear control system on a compact contractible region through its characteristic one-form. The homotopy splitting into exact and antiexact parts controls the nonlinear normal-form perturbation continuously. This is local/contractible, codimension one, and control-specific, but it already contains the correction mechanism behind a generic local QFUS claim.
- [Banaszuk-Swiech-Hauser (1996), least-squares integration](https://doi.org/10.1007/BF02551328) treats one-dimensional codistributions with a Hodge exact/inexact decomposition. Its least-squares integrating factor minimizes an upper bound, higher-order factors control derivatives, and Sobolev embedding yields uniform approximation under the paper's hypotheses. Merely changing from `L2` to derivative-sensitive or uniform norms is therefore not a novelty boundary.
- [Sluis-Banaszuk-Hauser-Murray (1996)](https://doi.org/10.1016/0167-6911(95)00006-2) treats smooth `m`-dimensional codistributions in Euclidean space and constructs an integrable approximation that agrees on an `m`-dimensional anchor submanifold. Its abstract does not state the compact global quotient estimate or obstruction classification sought here, but it blocks a novelty claim based only on “higher codimension plus homotopy construction.”
- [Alberti-Massaccesi-Merlo (2025)](https://arxiv.org/abs/2506.03715) proves nullity of sufficiently regular tangency sets for a `C1` surface tangent to a non-involutive `C1` distribution, with sharp counterexamples below stated fractional thresholds. This is a tangency/rough-regularity theorem, not a coercive nearby-foliation theorem; it is an orthogonal sharpness boundary, not support for QFUS correction.
- [Wang (2017), deformation-complex rigidity framework](https://arxiv.org/abs/1712.00808) gives a Nash-Moser-style rigidity framework when the relevant deformation cohomology vanishes and tame estimates are available around a compact submanifold. It identifies what a genuine nonlinear QFUS theorem would have to supply; it does not itself furnish the desired explicit Levi-to-foliation estimate.

**M0 verdict.** Local codimension-one correction and finite Fourier/Hodge coercivity are subsumed. Recent rough-tangency results address a different conclusion. The only plausible remaining route is a genuinely nonlinear, compact, higher-codimension theorem with an explicit gauge/period slice and a tame inverse estimate, or a bounded-geometry no-go sequence after those kernels are removed. The broad headline is retired until such a result exists.

## Remaining plausible frontier

A publishable successor needs a genuinely new component: a higher-codimension, gauge-invariant coercive estimate modulo diffeomorphisms; a compactness/defect-concentration dichotomy; a sharp obstruction-dependent exponent; or a decisive family showing that even after fixed bounded geometry and characteristic-class constraints no uniform error bound can hold. None of those conclusions is asserted as proved here.

## N0 frequency-amplitude identity check (2026-08-03)

The family `theta_(epsilon,n)=epsilon sin(nz)` separates uniform coefficient
convergence from derivative/Levi behavior, but it does not create a new
compactness mechanism.

- The identities are a one-mode Fourier calculation. The earlier
  [least-squares integration paper](https://doi.org/10.1007/BF02551328) already
  places derivative-sensitive codistribution correction inside a Hodge/Sobolev
  framework, so the factor `epsilon*n` is not a new quantitative-Frobenius
  principle.
- In the critical sequence `epsilon_n=1/n`, the Levi field is `cos(nz)`: it is
  weakly null but retains nonzero quadratic energy. This is the elementary
  periodic example of the mechanism treated by
  [Gerard's microlocal defect measures](https://doi.org/10.1080/03605309108820822),
  rather than a new measure attached specifically to distributions.
- The corresponding quadratic defect is homogeneous Haar mass. It contains no
  concentration set, is unchanged by constant coefficient-circle rotation,
  and loses microscopic translation phase. The supercritical example is not
  compact because its energy diverges.

**N0 verdict:** known calibration. The exact Lean lemma is useful to the project
because it proves that small update amplitude does not control a
frequency-weighted commutator. The proposed N1 intrinsic defect-measure route is
parked: this family supplies no invariant beyond standard Fourier/Hodge and
microlocal-defect theory.

## N1 order-sensitive bracket identity check (2026-08-03)

The nilpotent `2 x 2` calibration has an exact signed order effect, but every
surviving term has a standard identity.

- [Trotter's product formula](https://doi.org/10.1090/S0002-9939-1959-0108732-6)
  is the foundational operator-product predecessor.
- [Strang's symmetric construction](https://doi.org/10.1137/0705041) is the
  direct predecessor for cancellation of the leading nonsymmetric splitting
  error.
- [Friz and Oberhauser](https://doi.org/10.1016/j.jfa.2009.02.010) show how
  nonstandard limiting area produces a Lie-bracket drift in rough differential
  equations.
- [Blanes, Casas and Murua](https://doi.org/10.1017/S0962492923000077) review
  the BCH/order-condition framework for Lie-Trotter, Strang, and higher
  splitting methods.

The exact finite residual proved here is useful because it prevents endpoint
drift, signed commutator area, and truncation error from being conflated. It is
not a new invariant: it is completely determined by ordinary generator
products and the step-2 schedule signature. The N1 stop condition fires, so N2
is not opened.
