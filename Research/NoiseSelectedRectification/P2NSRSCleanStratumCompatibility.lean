import Research.NoiseSelectedRectification.P2NSRSFibreSkeleton
import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition

/-!
# Local original-fibre recognition for the NSR-S skeleton

This is the second N0 node, following the blueprint in `P2_N0_PROOF_MAP.md`.
It turns the literal stratum membership of an NSR-S skeleton into a local
recognition theorem for the *original target fibre*.  The only added premise
is a pointwise F-side compatibility property; it is not an atlas, a tail
bound, a posterior statement, or a supplied determinant.

The result deliberately does not claim a measurable normal frame, a uniform
tube radius, or a nonlinear coarea formula.  Those are N1/N2 obligations.
-/

namespace VPSP.P2NSRSCleanStratumCompatibility

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- The minimal currently formalized F-side clean-stratum condition.  Its
compatibility clause is a local statement about the actual residual level
sets, so it cannot silently replace the original fibre by its projected
surrogate. -/
def HasCleanStratumCompatibility {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ContDiff ℝ 2 data.forward ∧
    ∀ alpha x, x ∈ data.stratum alpha →
      HasLocalProjectedFibreCompatibility data.forward x

/-- The classical full-output-rank regime is a derived subcase of the NSR-S
clean-stratum interface.  It needs neither a local chart nor an additional
fibre-recognition hypothesis: at such a point the frozen range projection is
injective, so it preserves the literal equality of residual values.  This
lemma is deliberately pointwise in the declared strata, leaving genuinely
rank-deficient branches to the separate geometry route. -/
theorem hasCleanStratumCompatibility_of_fullOutputRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (hfull : ∀ alpha x, x ∈ data.stratum alpha →
      (fderiv ℝ data.forward x).toLinearMap.range = ⊤) :
    HasCleanStratumCompatibility data := by
  refine ⟨hC2, ?_⟩
  intro alpha x hx
  exact hasLocalProjectedFibreCompatibility_of_fderiv_range_eq_top
    data.forward x (hfull alpha x hx)

/-- Literal membership in a declared stratum is enough to recover the
residual target equation.  The target is therefore not duplicated as a
second fibre field in the compatibility layer. -/
theorem forward_eq_target_of_mem_stratum {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) {x : NSRSAmbient d}
    (hx : x ∈ data.stratum alpha) :
    data.forward x = data.target := by
  have hx_union : x ∈ ⋃ beta, data.stratum beta := Set.mem_iUnion.2 ⟨alpha, hx⟩
  rw [← data.fibre_eq_iUnion] at hx_union
  exact hx_union

/-- At a literal stratum point, the Gram factor stored as a definition in
the skeleton is exactly the true intrinsic normal Gram factor of `DF(x)`.
No frame, determinant, or coarea coefficient is supplied as data. -/
theorem normalGram_eq_trueNormalGram {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    data.normalGram x = normalGramFactor (submersionNormalRestriction data.forward x) := by
  exact normalGramFactor_rankSelectedNormalRestriction_eq data.forward x

/-- The F-side compatibility predicate derives a genuine local
rank-selected product chart for the original target fibre.  The conclusion
is written using `data.target`, rather than a hidden level value, and the
source neighbourhood is explicitly returned for N1 to refine. -/
theorem exists_local_original_target_fibre_recognition
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ u : Set (NSRSAmbient d), u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart data.forward (hclean.1.of_le (by norm_num)) x).source ∧
      ∀ ⦃z : NSRSAmbient d⦄, z ∈ u →
        (data.forward z = data.target ↔
          rankSelectedOrthogonalProductChart data.forward (hclean.1.of_le (by norm_num)) x z ∈
            ({derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)} ×ˢ Set.univ)) := by
  rcases exists_local_rankSelectedOriginalFibreRecognition data.forward
    (hclean.1.of_le (by norm_num)) x
    (hclean.2 alpha x hx) with ⟨u, hu, husource, hrecognition⟩
  refine ⟨u, hu, husource, ?_⟩
  intro z hz
  have htarget : data.forward x = data.target := forward_eq_target_of_mem_stratum data alpha hx
  have hiff := hrecognition hz
  change data.forward z = data.target ↔ _
  simpa [originalFibre, htarget] using hiff

end

end VPSP.P2NSRSCleanStratumCompatibility

#print axioms VPSP.P2NSRSCleanStratumCompatibility.forward_eq_target_of_mem_stratum
#print axioms VPSP.P2NSRSCleanStratumCompatibility.hasCleanStratumCompatibility_of_fullOutputRank
#print axioms VPSP.P2NSRSCleanStratumCompatibility.normalGram_eq_trueNormalGram
#print axioms VPSP.P2NSRSCleanStratumCompatibility.exists_local_original_target_fibre_recognition
