# QTDS submission scope and ownership boundary

> **Current scope correction (2026-11-25):** The user directed that all
> project files may serve the present QTDS submission. The active task table
> is [`../submission/todo.json`](../submission/todo.json); current review
> materials are in `../../outputs/QTDS_Submission_Package/working-review-draft/`.
> The former date-based and workstream exclusions below are historical and
> do not restrict current reuse. Historical work must still be checked under
> its actual hypotheses, provenance and overlap; Lean coverage, independent
> review and author/owner sign-off remain explicit gates. Nothing here
> authorizes submission or claims that the full paper is formalized.


This directory records the QTDS revision of the first manuscript, including
the recorded finite-time, local-basin, and elementary nonperiodic-profile
consequences authorized for this submission.

**Historical authorization (2026-10-23; superseded for current routing):** the author previously requested
the v4 parabolic-dynamics proof program in `../submission/todo.json`. It permits
the directly derived dynamical results already in the current manuscript. The
user has now instructed that the frozen Lean proof companion be prepared for
QTDS as Online Resource 1. This changes the submission packaging path, not the
mathematical claim boundary: use only the existing frozen Lean source subset;
do not author new Lean proofs or edit Lean-workstream source/configuration
files. The specific resource archive, its exact limitations, and approval gates
are recorded in `QTDS_LEAN_SUPPLEMENT_DECISION.md` and
`QTDS_UPLOAD_MANIFEST.md`. Coauthor and Lean-workstream-owner approval remain
required before upload.

## Historical permitted QTDS changes

- `../en/main.tex`: title, abstract, introduction, section and theorem
  presentation, terminology, figure and Online Resource captions, conclusion,
  bibliography positioning, and author-confirmed submission statements;
- The Online Resource citation and caption may describe only the exact frozen
  candidate in the package manifest; they must preserve all recorded coverage
  limits and must not imply that later dynamical results are formalized;
- `../submission/cover_letter_template.md`: QTDS-facing submission language;
- documents in this `QTDS/` directory: revision plan, review mirror, and
  submission checklist.

## Historical mathematical and Lean boundary

- The mathematical content is fixed to the manuscript/result inventory
  available on or before **2026-08-24**.  Do not add later theorems, lemmas,
  proof obligations, formalizations, examples, or claims intended for the
  second paper.
- All canonical Lean sources and workstream-owned build/configuration files
  remain owned by the separate Lean workstream and must not be edited in this
  QTDS revision. A self-contained package wrapper may select and bundle the
  frozen source closure for Online Resource 1, but it must not change any Lean
  source module or broaden the checked claim set; the Lean owner must reproduce
  and approve the exact archive.
- The analytic hypotheses, statements, formulae, estimates, and proofs in
  the first manuscript are not to be changed for journal positioning, except
  for a correction that makes an already available argument logically
  complete without changing its result or scope, or for the recorded direct
  finite-time corollary below.

The intended change is a reframing from a posterior-first presentation to a
global spatial selection theorem for one-step preimage components of an
explicit skew-product map.  The normalized Gaussian residual measure remains
the precise analytical selection mechanism.  The dynamical payoff is stated
as selected-law basin concentration, uniform compact-base entry, and an
explicit finite entrance probability estimate, not as a random or invariant
law.

## Recorded direct finite-time corollary

On 2026-09-24, the authors authorized one narrow dynamical consequence of the
existing theorem to be stated explicitly.  For \(p=(0,0)\), the already proved
identity \(F_g^{-1}(\{p\})=(\mathbb R\times\{0\})\cup\{(z,1):z\in Z_g\}\)
and the existing weak limit \(\mu_{g,\varepsilon}\Rightarrow\nu_g\) imply
\((F_g)_\#\nu_g=\delta_p\) and, by continuity of every fixed iterate,
\((F_g^n)_\#\mu_{g,\varepsilon}\Rightarrow\delta_p\) for each fixed
\(n\ge1\).  The corollary adds no hypothesis, estimate, noncompact tail
argument, later result, or claim about long-time limiting dynamics; it is the
continuous-mapping consequence of the frozen first-paper theorem.

The same first-stage scalar estimate also supports the explicitly stated
uniform-rectangle proposition: on each controlled rectangle the deterministic
orbits converge at a uniform \(O(n^{-1/2})\) rate, and the selected-law
corollary transfers this to a post-burn-in neighbourhood probability bound.
This is still a finite-time deterministic consequence, not a uniform-(n)
bounded--Lipschitz theorem or a random-dynamical-systems result.

For the globally bounded admissible subclass, the first-stage scalar identity
also proves the basin inclusion
\(\mathcal A_g(p_0)=\mathbb R\times(-1,2)\).  For admissible bounded profiles,
the selected-law mass of this basin tends to one (with the displayed
finite-noise tail estimate), and the post-burn-in neighbourhood
statement is formulated as a joint countable-intersection event.  This
subclass result is included without importing any later proof development.
The compact-base entry proposition and its Gaussian boundary-layer corollary
add a fixed-map finite-time entry estimate: outside a compact subinterval of
the exact base basin, the selected initial law has an explicit
\(\eps^{-1}e^{-c_\alpha/\eps^2}\) bound.  This estimate is combined with the
deterministic entry time and the local rate without taking a joint
\(n,\eps\) limit.
In the bounded subclass, noncompactness is therefore a selection-law issue
(sheet and root-family tail assembly), not a claim of forward fibre escape.
The deterministic basin-strip estimate is uniform over any bounded profile
family with a common sup-norm bound, but the selected-law convergence remains
profile-specific.
The family estimate itself requires only continuity and boundedness; the
selection hypotheses are reintroduced member-by-member when the Gaussian
theorem is invoked.

## Recorded proof correction

On 2026-09-24, the proof of the pre-cutoff periodic-admissibility lemma was
rewritten on the circle \(\mathbb R/L\mathbb Z\).  The former interval wording
could omit the periodic translate of an endpoint zero when establishing the
exterior gap.  The corrected proof uses the same finite simple-zero and
periodicity argument to obtain the same separation, uniform coercivity, and
gap constants.  It adds no hypothesis, theorem, estimate, example, or
post-cutoff mathematical result.

## Cutoff traceability check

The repository history was checked on 2026-09-24.  The last committed change
to `../en/main.tex` after the 2026-08-24 mathematical cutoff is commit
`2b22fc3` (2026-08-26).  Its diff changes only bibliography capacity,
bibliographic metadata, and reference links; it adds no theorem, hypothesis,
formula, estimate, proof step, example, or mathematical claim.  The preceding
committed manuscript state is dated 2026-08-09.  Thus the QTDS reframing uses
the pre-cutoff mathematical manuscript, subject to the ordinary author review
of the current uncommitted editorial changes.

The screened comparison preprint P. Ievlev, *Laplace asymptotics near
stratified minimum sets*, arXiv:2608.02626, was first submitted to arXiv on
2026-07-22 (the [arXiv API record](https://export.arxiv.org/api/query?id_list=2608.02626)
reports that date for v1).  It is pre-cutoff contextual reading only.  It is
not used as a source of any new theorem, proof, hypothesis, or mathematical
claim, and it is not included in the QTDS submission reference list unless an
author later verifies published or accepted status.

## Recorded local-stability extension

On 2026-09-25, the authors authorized one further narrow dynamical extension:
the fixed point ((0,0)) is proved locally asymptotically stable for the same
map class.  The proof uses only the exact identity
(p^{\circ2}(y)=y-2y^3+y^4), local boundedness of (g), and the fibre
equation (x_{n+1}=y_n g(x_n)).  It introduces no new profile hypothesis,
noncompact estimate, Lean file, long-time attractor claim, or second-paper
result; it makes the finite-time dynamical connection explicit.

## Recorded basin-mass and nonperiodic-profile extensions

On 2026-09-25, the authors authorized two direct consequences used to close
the remaining QTDS reviewer gaps.  First, the local stability rectangle is a
continuity set for the already proved limiting law, so its selected
finite-noise mass converges to the explicit positive sheet integral; because
the rectangle stays inside every prescribed local neighbourhood for all
iterates, this yields a positive lower limit for the infinite-time staying
set and a bound uniform in the forward-time index.  The two-step identity
also gives the elementary local \(O(n^{-1/2})\) orbit rate.  Letting the
fibre width tend to infinity while shrinking the base height then gives the
direct basin-capture consequence
\(\mu_{g,\varepsilon}(\mathcal A(p_0))\to1\).  This uses only the existing
weak limit and the rectangle construction; it is not a global attractor
theorem for a larger class.
Second, the profile
\(g_\ast(x)=\sin(x+\tfrac14\tanh x)\) is checked directly to satisfy the
same separation, coercivity, and exterior-gap hypotheses while its zero set
is genuinely nonperiodic.  These are elementary one-dimensional deductions
from the existing map-side framework.  They add no general theorem,
long-time statement, Lean material, or second-paper result.

As a further direct consequence of the same parity estimate, the manuscript
now records an explicit finite entrance time into any prescribed local
rectangle: after choosing the high-probability rectangle \(V_R\), the time
\(N(R,a,b)\) is independent of \(\varepsilon\) and
\(\mu_{g,\varepsilon}(F_g^{-N}(W_{a,b}))\) can be made arbitrarily close to
one.  This is a fixed-map, fixed-target entrance estimate; it is not a
joint \(n,\varepsilon\) limit, a random transition-kernel result, or a global
attractor theorem.  The basin statement is likewise a selected-law
probability statement and does not describe the geometry of the entire basin.

The notation repair replacing the overloaded sheet symbol by \(S_\rho\), and
the renaming of internal labels that incorrectly suggested periodicity, are
editorial corrections only.
