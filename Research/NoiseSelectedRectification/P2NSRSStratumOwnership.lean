import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility

/-!
# Literal local stratum ownership for NSR-S

The bare `NSRSFibreSkeleton` permits arbitrary measurable refinements of the
same fibre.  This predicate is the minimal geometry-side repair: locally at a
declared stratum point, the literal target fibre has one unambiguous owner.
It is a proposition over the existing residual and literal strata, not an
atlas, a chosen normal frame, an integrability hypothesis, or a posterior
bound.

It is needed before an IFT recognition of the *whole* fibre can be read as a
normal chart for an individual Hausdorff stratum.
-/

namespace VPSP.P2NSRSStratumOwnership

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- Every literal stratum is locally the entire target fibre near each of
its own points.  This excludes arbitrary measurable refinements while still
using only the residual, target, and declared literal strata. -/
def HasLocalStratumOwnership {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ alpha x, x ∈ data.stratum alpha →
    ∃ u : Set (NSRSAmbient d), u ∈ 𝓝 x ∧
      ∀ ⦃z : NSRSAmbient d⦄, z ∈ u →
        (data.forward z = data.target ↔ z ∈ data.stratum alpha)

/-- A quantitative literal separation condition sufficient for local
stratum ownership.  It refers to the exact zero fibre and literal strata,
not to a preselected chart cover.  Periodic mixed-codimension calibrations
must discharge this condition from their actual geometry before it can be
used by NSR-S. -/
def HasPositiveStratumIsolation {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ alpha x, x ∈ data.stratum alpha →
    ∃ r : ℝ, 0 < r ∧
      Metric.ball x r ∩ data.zeroFibre ⊆ data.stratum alpha

/-- Quantitative physical branch isolation derives local ownership of the
actual target fibre.  This bridge is intentionally one-way: local ownership
does not itself provide a uniform or integrable isolation radius. -/
theorem HasPositiveStratumIsolation.toLocalStratumOwnership
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hisolation : HasPositiveStratumIsolation data) :
    HasLocalStratumOwnership data := by
  intro alpha x hx
  rcases hisolation alpha x hx with ⟨r, hr, hr_owner⟩
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  intro z hz
  constructor
  · intro htarget
    apply hr_owner
    refine ⟨hz, ?_⟩
    change data.forward z - data.target = 0
    exact sub_eq_zero.mpr htarget
  · intro hz_stratum
    exact forward_eq_target_of_mem_stratum data alpha hz_stratum

/-- Under literal local ownership, N0's original-fibre recognition becomes
recognition of the particular literal stratum.  This is the missing logical
bridge between a full-fibre IFT chart and an individual clean branch. -/
theorem exists_local_stratum_recognition
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ u : Set (NSRSAmbient d), u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source ∧
      ∀ ⦃z : NSRSAmbient d⦄, z ∈ u →
        (z ∈ data.stratum alpha ↔
          rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x z ∈
              ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ)) := by
  rcases howner alpha x hx with ⟨u_owner, hu_owner, howner_recognition⟩
  rcases exists_local_original_target_fibre_recognition data hclean alpha hx with
    ⟨u_fibre, hu_fibre, hu_source, hfibre_recognition⟩
  refine ⟨u_owner ∩ u_fibre, Filter.inter_mem hu_owner hu_fibre, ?_, ?_⟩
  · intro z hz
    exact hu_source hz.2
  · intro z hz
    rw [← howner_recognition hz.1]
    exact hfibre_recognition hz.2

end

end VPSP.P2NSRSStratumOwnership

#print axioms VPSP.P2NSRSStratumOwnership.exists_local_stratum_recognition
#print axioms VPSP.P2NSRSStratumOwnership.HasPositiveStratumIsolation.toLocalStratumOwnership
