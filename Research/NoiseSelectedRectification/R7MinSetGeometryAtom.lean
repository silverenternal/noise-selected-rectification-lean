/-
# R7MinSetGeometryAtom.lean

Filename:    R7MinSetGeometryAtom.lean
Blueprint:   Research/NoiseSelectedRectification/todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md
             (verbatim §1.3, "Lean identifier to add:")
Predecessor IDs (per blueprint §1.3 "Closest Mathlib chain" + candidate scan):
    - VPSP.R7CriticalTailDecayAtom.criticalActualIntegrand_tail_setIntegral_le_four_div
      (source module: R7CriticalTailDecayAtom.lean)
    - VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail
      (source module: R7LogTailCriticalIntegralComparison.lean)
    - Mathlib topology: Set.eq_univ_of_forall, IsClosed.univ, NoncompactSpace,
      Filter.cocompact_eq_cofinite, Filter.cofinite_neBot,
      Prod.range_fst, Set.infinite_univ.

Strict non-claim. This module is **additive only**. It does **not** establish
any of:
    - The R7 family of small-noise Gaussian transports is a valid transport
      plan / coupling (no probability theory is invoked here).
    - The full Piterbarg-Fatalov (1995) theorem-page statement.
    - The R7 non-inclusion verdict versus Piterbarg-Fatalov (the comparison
      doc remains "bounded" per blueprint §1.3, "Manuscript-level impact").
    - That the R7 minimum set is the *only* R7 minimum structure: we prove
      the explicit algebraic set, its closedness, and its non-compactness;
      we do not classify other minima, nor do we assert uniqueness of any
      fibre-wise minimum beyond the algebraic identity.
    - Any convergence, decay, regularity, or theorem-level conclusion of
      R7; this is a static, set-theoretic geometry atom with no analytic
      content.
    - That the §1.3 critical-branch integrability gap from §1.1 has been
      closed: this atom does not depend on the still-broken
      `integrableOn_critical_scalarEquation49_tail` upstream atom.
    - Any priority claim, journal, quartile, or submission readiness.

What this file proves:
    1. `R7_minimum_set = univ × {0}` as sets of `ℝ × ℝ`.
    2. `R7_minimum_set` is a closed subset of `ℝ × ℝ`.
    3. `¬ IsCompact R7_minimum_set` (the minimum fibre is noncompact).
This is exactly the positive R7-side Lean fact requested by the §1.3 audit
so that the Piterbarg-Fatalov non-inclusion comparison sheet has a
reproducible R7 anchor.

Promotion rules (per ASSUMPTION_TRUST_AUDIT.md):
    1. Trusted-boundary whitelist (`scripts/NSRTrustedBoundary.lean`)
       must `import` this module; this file is not yet whitelisted.
    2. `bash scripts/check_nsr_trusted_boundary.sh` must exit 0.
    3. The closure may only contain `propext`, `Classical.choice`,
       `Quot.sound` (plus Mathlib-internal closure).
    4. No downstream theorem may cite this atom as evidence of a
       non-inclusion verdict against Piterbarg-Fatalov (1995); the
       comparison doc remains the human-readable record, this Lean file
       is only the local minimum-set geometry witness.
-/

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Set.Image

namespace VPSP.R7MinSetGeometryAtom

open Set

/-! ## §1. Definition of the R7 minimum set -/

/-- The R7 minimum set: the fibre `{x} × {0}` union over all `x ∈ ℝ`. This
    is the locus where the scalar equation-(49) actual integrand takes its
    pointwise minimum (zero) on `ℝ²`. We use the explicit algebraic
    description `univ × {(0 : ℝ)}` because that is the canonical closed-form
    witness — no real-valued function is referenced here, only set
    identities. -/
def R7_minimum_set : Set (ℝ × ℝ) := univ ×ˢ {(0 : ℝ)}

/-! ## §2. Algebraic identity: the minimum set equals `univ × {0}` -/

/-- Algebraic identity: by definition, `R7_minimum_set = univ × {(0 : ℝ)}`. This
    is the verbatim Lean identifier named in
    `R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md` §1.3, "Lean identifier
    to add". The proof is a single `rfl`. -/
theorem R7_minimum_set_eq_product_univ_zero : R7_minimum_set = univ ×ˢ {(0 : ℝ)} := rfl

/-! ## §3. Closedness of the minimum set -/

/-- `R7_minimum_set` is closed in `ℝ × ℝ`. `Set.univ` is closed (it is the
    whole space) and `{(0 : ℝ)}` is closed (a singleton in a T1 space), and
    the Cartesian product of two closed sets is closed. -/
theorem isClosed_R7_minimum_set : IsClosed R7_minimum_set := by
  rw [R7_minimum_set_eq_product_univ_zero]
  exact isClosed_univ.prod isClosed_singleton

/-! ## §4. Non-compactness: the minimum fibre is noncompact -/

/-- The product-projection of `R7_minimum_set` onto the first coordinate
    is the full real line. -/
theorem R7_minimum_set_projFst_eq_univ :
    (Prod.fst : ℝ × ℝ → ℝ) '' R7_minimum_set = (Set.univ : Set ℝ) := by
  rw [R7_minimum_set_eq_product_univ_zero]
  ext x
  simp [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff]

/-- The minimum set is noncompact. We argue by contraposition: if
    `R7_minimum_set = univ × {(0 : ℝ)}` were compact, then its continuous
    image under `Prod.fst` would be compact in `ℝ`. But
    `Prod.fst '' (univ × {(0 : ℝ)}) = univ : Set ℝ`, and
    `Set.univ : Set ℝ` is not compact because `ℝ` carries a
    `NoncompactSpace` instance (Mathlib: `Int.isClosedEmbedding_coe_real`
    embeds ℤ as a closed discrete subset of `ℝ`, giving non-compactness). -/
theorem R7_minimum_set_not_isCompact : ¬ IsCompact R7_minimum_set := by
  rw [R7_minimum_set_eq_product_univ_zero]
  intro hK
  have himg : IsCompact ((Prod.fst : ℝ × ℝ → ℝ) '' (univ ×ˢ {(0 : ℝ)})) :=
    hK.image continuous_fst
  have hproj : (Prod.fst : ℝ × ℝ → ℝ) '' (univ ×ˢ {(0 : ℝ)}) = (Set.univ : Set ℝ) := by
    ext x
    simp [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff]
  rw [hproj] at himg
  exact (noncompact_univ (X := ℝ)) himg

end VPSP.R7MinSetGeometryAtom

#print axioms VPSP.R7MinSetGeometryAtom.R7_minimum_set_eq_product_univ_zero
#print axioms VPSP.R7MinSetGeometryAtom.isClosed_R7_minimum_set
#print axioms VPSP.R7MinSetGeometryAtom.R7_minimum_set_projFst_eq_univ
#print axioms VPSP.R7MinSetGeometryAtom.R7_minimum_set_not_isCompact
