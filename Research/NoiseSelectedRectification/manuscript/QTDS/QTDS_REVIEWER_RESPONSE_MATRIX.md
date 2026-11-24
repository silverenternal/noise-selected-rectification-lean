# QTDS reviewer-risk response matrix

**Updated:** 2026-09-26  
**Scope:** editorial positioning and submission readiness, including the
v4 parabolic results, the v5 finite-scale crossover, the v6 finite-window
path and diagonal theorems, and the first-stage-derived v7 supercritical
path and sub-noise entrance theorems.
No item imports a second-paper result or changes Lean.

| Reviewer concern | Manuscript-side resolution | Residual risk / final check |
| --- | --- | --- |
| “This is not a dynamical-systems paper.” | The explicit skew-product has an exact basin, sharp parabolic parity vectors, a selected-law limit in (C([0,T],\mathbb R^2)^2) for whole even/odd paths, and a direct supercritical two-parity path law. Global noncompact selection supplies the initial law for these deterministic orbit results. | The result remains model-specific; it does not claim random dynamics, an invariant measure, or a general normal-form theorem. |
| “The forward consequence is tautological.” | The map has a nonhyperbolic but locally attracting fixed point: \(p'(0)=-1\), while \(p^{\circ2}(y)=y-2y^3+y^4\) contracts locally. The exact basin and sharp crossover proof describe actual orbit evolution, not only the one-step pushforward identity. | The claims are for bounded profiles and specified joint scales, not arbitrary profiles, a random transition kernel, or uniform-in-\(n\) BL convergence. |
| “There is no sharp long-time dynamical result.” | The v4 theorem gives (n y_n^2\to1/2) and opposite parity vectors. The v6 theorem gives finite parabolic-time path convergence; v7 now gives both parity paths uniformly on every positive supercritical time interval, with \(t^{-1/2}\) limit curves. The one-time atoms and sub-noise first-entrance law follow from separate direct estimates. | Fixed-positive-noise long-time laws still require basin conditioning. The path statement excludes \(t=0\), where its limit is singular, and does not give a continuous limit for the raw parity-alternating trajectory. Independent human mathematical review remains pending. |
| “The noise is being described as dynamics.” | The manuscript treats the Gaussian law as an ambient selection mechanism for deterministic hitting geometry, then proves its deterministic fixed-time forward-image consequence by pushforward. | The paper does not introduce a separate transition kernel; preserve this precise formulation. |
| “If the profile is bounded, where is the noncompact dynamical effect?” | The bounded-profile theorem deliberately separates the roles: forward fibre escape is ruled out on the basin strip, while noncompactness remains decisive in the Gaussian tail assembly over the sheet and root family that selects the initial law. | No claim is made that noncompactness produces forward escape for every admissible profile. |
| “Is the bounded-profile result parameter-robust?” | A deterministic proposition now gives the exact basin \(\mathbb R\times(-1,2)\) and the explicit local rate \(\sqrt{3}(1+2M)(n+1)^{-1/2}\) uniformly for every continuous profile in any family with \(\sup\|g\|_\infty\le M\). A separate finite-noise estimate controls basin-exterior mass for each bounded admissible profile. | The deterministic uniformity uses only boundedness; no uniform selected-law limit in (g) is claimed. |
| “The conclusion is just local codimension counting.” | The introduction and proof architecture isolate the four global tasks: physical allocation, derived Gaussian packing, low-energy complement exclusion, and common-normalizer/tightness control. | The theorem remains deliberately model-specific; it does not claim a general stratified Laplace theorem. |
| “Where is the noncompact contribution?” | The abstract and introduction now distinguish the continuous Gaussian sheet tail from the discrete packed root-family tail, and state that their spatial cutoffs are chosen before the small-noise limit to give fixed compact containment. | This is the precise noncompact innovation of the current planar theorem; no general higher-dimensional theorem is claimed. |
| “Nonperiodicity is cosmetic.” | In addition to the amplitude-modulated lattice example, Proposition genuinely-aperiodic checks \(g_\ast(x)=\sin(x+\tfrac14\tanh x)\).  Its ordered zero spacings are uniformly separated, nonconstant, and converge to \(\pi\), so the zero set itself is genuinely nonperiodic. | The theorem still assumes only literal uniform conditions; no arbitrary nonperiodic class is claimed. |
| “The sheet/tube notation is ambiguous.” | The exact sheet remains \(S=\mathbb R\times\{0\}\); the physical tube in the exterior-gap lemma is now named \(S_\rho=\mathbb R\times(-\rho,\rho)\).  Internal theorem labels have also been renamed so that nonperiodic results do not carry misleading periodic names. | Recompile and check all cross-references after any future notation edit. |
| “Why assume \(C^3\)?” | The paper now says that \(C^3\) is the inherited uniform profile class and makes no sharp-regularity claim; it also identifies the actual inputs of the global argument (physical cells, common coercivity, exterior gap, and Gaussian domination). | Do not weaken the theorem’s regularity without a separate mathematical audit. |
| “Does the periodic verification really give the exterior gap at an endpoint zero?” | The periodic-admissibility proof works on the circle \(\mathbb R/L\mathbb Z\), explicitly identifies circle distance with distance to the periodic lift, and then obtains the exterior gap on the real line. | This completes the old endpoint wording without changing the lemma or theorem class. |
| “The scalar escape result is off-topic.” | The complete scalar calibration and its proposition now appear in Appendix B; the main text gives only its precise boundary role. No information or conclusion was removed. | It remains deliberately non-dynamical and is not offered as a second model. |
| “The references are too sparse or padded.” | The related-work section compares the orbit-process results to a QTDS degenerate-fixed-point study, the hitting-layer mechanism to a QTDS skew-product study, and the Gaussian assembly to relevant analytic sources. A v7 search found no verified close theorem from noisy metadata retrieval. | The Yang--Deng comparison is limited by accessible abstract-level material; a domain expert must still assess priority. Do not add lexical matches or claim the absence of earlier path results. |
| “The formal supplement is not a citable submission object.” | The current manuscript follows the no-supplement path: every Lean, formal-verification, companion-proof-file, and reproducibility-supplement claim has been removed, while `QTDS_LEAN_SUPPLEMENT_DECISION.md` preserves the separate-workstream audit.  No Lean-owned file has been changed. | If the authors later reverse this decision, they must first freeze and independently check an exact Online Resource, then restore only matching manuscript claims. |
| “Does the theorem require infinitely many isolated preimages?” | The source and cover letter now say `finite or countable` wherever the theorem class is described. | The periodic subclass has infinitely many roots; the theorem itself intentionally also covers finite root sets. |
| “Declarations are missing.” | The author metadata form, upload manifest, and cover-letter placeholders list every author-confirmed fact still required. | **Author gate:** corresponding email, contributions, funding, interests, data/code availability, originality, and AI-use classification must be completed with verified facts before upload. |

## Final desk-screen answer

The manuscript proves a global small-noise selection law on the complete
one-step hitting layer of a fixed point of the explicit planar skew-product
\(F_g(x,y)=(yg(x),y(y-1))\).  Its noncompact codimension-one sheet and a
finite or countable family of codimension-two preimages are dynamically
defined by the two base preimages of the fixed point.  The nontrivial content
is the global assembly that shows the local evidence comparison survives the
noncompact, countable geometry.  The resulting selected law is pushed to the
fixed-point Dirac law by one iterate, and every fixed finite-time pushforward
of the finite-noise law converges to that Dirac law.
### Round-4 pre-emptive clarifications

| Likely concern | Manuscript response | Deliberate boundary |
|---|---|---|
| “The dynamics is only a continuous-mapping corollary.” | The whole-path theorem proves convergence in a continuous-path topology, and the direct supercritical theorem uses a new uniform reciprocal-square estimate on normal-coordinate annuli. The global noncompact selection estimate supplies their initial law. | No global-attractor, random-kernel, invariant-measure, or uniform sharp estimate through (u=0) is claimed. |
| “The exterior gap is tautological.” | A concrete sufficient subclass (g(x)=a(x)\sin x), (0<m\le a\le M), is given, with (eta=m\sin\rho) away from (pi\mathbb Z). | The theorem is not asserted for arbitrary noncompact fibres. |
| “Gaussian posterior language is too broad.” | The measure is called a posterior-style normalized residual weighting and its Gaussian prior dependence is stated explicitly. | No prior universality or separate Bayesian observation model is claimed. |
