import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Cross-pivot continuity of the intrinsic normal Gram on constant-rank
loci. A fixed-base adjoint transport gives a local quotient of continuous
fixed-domain volume factors. No continuous normal frame, constant kernel,
or canonical pivot pattern is assumed. -/

namespace VPSP.P2ConstantRankNormalGramContinuity

open Filter Topology
open VPSP.P1FiniteDimensionalSubmersionNormal VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {T : Type*} [TopologicalSpace T]

theorem continuous_normalGramFactor {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B : T → U →L[ℝ] V) (hB : Continuous B) :
    Continuous (fun t => normalGramFactor (B t)) := by
  have hadj : Continuous (fun t => (B t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hB
  have hc := ((ContinuousLinearMap.compL ℝ U V U).continuous.comp hadj).clm_apply hB
  have hd := (ContinuousLinearMap.continuous_det.comp hc).sqrt
  apply hd.congr
  intro t
  change √((B t).adjoint.comp (B t)).det = normalGramFactor (B t)
  rw [← normalGramFactor_sq_eq_det_adjoint_comp, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (normalGramFactor_nonneg _)]

def normalTransport (A₀ A : E →L[ℝ] F) : canonicalNormalSpace A₀ →L[ℝ] E :=
  A.adjoint.comp (canonicalNormalRestriction A₀)

theorem normalTransport_mem (A₀ A : E →L[ℝ] F) (n : canonicalNormalSpace A₀) :
    normalTransport A₀ A n ∈ canonicalNormalSpace A := by
  rw [canonicalNormalSpace_eq_adjoint_range, ContinuousLinearMap.adjoint_toLinearMap]
  exact ⟨canonicalNormalRestriction A₀ n, rfl⟩

theorem normalTransport_injective_at_base (A : E →L[ℝ] F) :
    Function.Injective (normalTransport A A) := by
  intro u v h
  apply canonicalNormalRestriction_injective A
  have hh : (A.adjoint.comp A) ((u : E) - (v : E)) = 0 := by
    simpa [normalTransport, canonicalNormalRestriction, map_sub] using sub_eq_zero.mpr h
  have hk : (u : E) - (v : E) ∈ A.toLinearMap.ker := by
    rw [← ContinuousLinearMap.ker_adjoint_comp_self]
    exact hh
  exact sub_eq_zero.mp (by simpa [map_sub, canonicalNormalRestriction] using hk)

theorem continuous_normalTransport (A : T → E →L[ℝ] F) (hA : Continuous A) (a : T) :
    Continuous (fun t => normalTransport (A a) (A t)) := by
  exact ((ContinuousLinearMap.compL ℝ (canonicalNormalSpace (A a)) F E).continuous.comp
    (ContinuousLinearMap.adjoint.continuous.comp hA)).clm_apply continuous_const

theorem normalTransport_range_eq_of_rank_eq (A₀ A : E →L[ℝ] F)
    (hrank : Module.finrank ℝ A₀.toLinearMap.range = Module.finrank ℝ A.toLinearMap.range)
    (hinj : Function.Injective (normalTransport A₀ A)) :
    (normalTransport A₀ A).toLinearMap.range = canonicalNormalSpace A := by
  have hdim : Module.finrank ℝ (canonicalNormalSpace A₀) =
      Module.finrank ℝ (canonicalNormalSpace A) := by
    rw [canonicalNormalSpace_eq_adjoint_range, canonicalNormalSpace_eq_adjoint_range,
      LinearMap.finrank_range_adjoint, LinearMap.finrank_range_adjoint]
    exact hrank
  apply Submodule.eq_of_le_of_finrank_le
  · rintro y ⟨u, rfl⟩
    exact normalTransport_mem A₀ A u
  · rw [LinearMap.finrank_range_of_inj hinj, hdim]

theorem normalGram_eq_transport_quotient (A₀ A : E →L[ℝ] F)
    (hrank : Module.finrank ℝ A₀.toLinearMap.range = Module.finrank ℝ A.toLinearMap.range)
    (hpos : 0 < normalGramFactor (normalTransport A₀ A)) :
    normalGramFactor (canonicalNormalRestriction A) =
      normalGramFactor (A.comp (normalTransport A₀ A)) /
        normalGramFactor (normalTransport A₀ A) := by
  have hinj : Function.Injective (normalTransport A₀ A) :=
    ((normalTransport A₀ A).toLinearMap.normDet_ne_zero_tfae.out 0 4).mp hpos.ne'
  have hcomp := LinearMap.normDet_comp
    (normalTransport A₀ A).toLinearMap A.toLinearMap
  have hrestrict := congrArg
    (fun S : Submodule ℝ E => (A.toLinearMap.domRestrict S).normDet)
    (normalTransport_range_eq_of_rank_eq A₀ A hrank hinj)
  rw [hrestrict] at hcomp
  apply (eq_div_iff hpos.ne').mpr
  exact hcomp.symm

theorem continuousWithinAt_normalGram_of_rank_eq
    (A : T → E →L[ℝ] F) (hA : Continuous A) (s : Set T) (a : T)
    (hrank : ∀ t ∈ s, Module.finrank ℝ (A a).toLinearMap.range =
      Module.finrank ℝ (A t).toLinearMap.range) :
    ContinuousWithinAt (fun t => normalGramFactor (canonicalNormalRestriction (A t))) s a := by
  let C := fun t => normalTransport (A a) (A t)
  have hC : Continuous C := continuous_normalTransport A hA a
  have hden : Continuous (fun t => normalGramFactor (C t)) := continuous_normalGramFactor C hC
  have hnum : Continuous (fun t => normalGramFactor ((A t).comp (C t))) :=
    continuous_normalGramFactor _
      (((ContinuousLinearMap.compL ℝ (canonicalNormalSpace (A a)) E F).continuous.comp hA).clm_apply hC)
  have hpos : 0 < normalGramFactor (C a) :=
    normalGramFactor_pos_of_injective _ (normalTransport_injective_at_base (A a))
  have hevent : ∀ᶠ t in 𝓝 a, 0 < normalGramFactor (C t) :=
    (continuousAt_const.eventually_lt hden.continuousAt hpos)
  have heq : (fun t => normalGramFactor (canonicalNormalRestriction (A t))) =ᶠ[𝓝[s] a]
      (fun t => normalGramFactor ((A t).comp (C t)) / normalGramFactor (C t)) := by
    filter_upwards [hevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hts
    exact normalGram_eq_transport_quotient (A a) (A t) (hrank t hts) ht
  exact (hnum.continuousAt.div hden.continuousAt hpos.ne').continuousWithinAt.congr_of_eventuallyEq
    heq (normalGram_eq_transport_quotient (A a) (A a) rfl hpos)

theorem continuousOn_normalGram_on_rank_locus
    (A : T → E →L[ℝ] F) (hA : Continuous A) (r : ℕ) :
    ContinuousOn (fun t => normalGramFactor (canonicalNormalRestriction (A t)))
      {t | Module.finrank ℝ (A t).toLinearMap.range = r} := by
  intro a ha
  apply continuousWithinAt_normalGram_of_rank_eq A hA
  intro t ht
  exact ha.trans ht.symm

/-- The actual normal Gram of a C1 map is continuous along every fixed-rank
locus, with no restriction on the canonical pivot pattern. -/
theorem continuousOn_liveNormalGram_on_rank_locus
    (f : E → F) (hf : ContDiff ℝ 1 f) (r : ℕ) :
    ContinuousOn (fun x => normalGramFactor (submersionNormalRestriction f x))
      {x | Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range = r} :=
  continuousOn_normalGram_on_rank_locus (fderiv ℝ f)
    (hf.continuous_fderiv (by norm_num)) r

/-- Cross-pivot continuity of the actual NSR-S derivative-derived normal Gram
on each fixed normal-rank locus. -/
theorem continuousOn_dataNormalGram_on_rank_locus
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (r : ℕ) : ContinuousOn data.normalGram {x | data.normalRank x = r} := by
  apply (continuousOn_liveNormalGram_on_rank_locus data.forward
    (hclean.1.of_le (by norm_num)) r).congr
  intro x _
  exact VPSP.P2NSRSCleanStratumCompatibility.normalGram_eq_trueNormalGram data x

/-- The inverse normal-volume factor is also continuous across pivot changes
on a fixed-rank locus. Its positivity is derived, not assumed. -/
theorem continuousOn_reciprocal_dataNormalGram_on_rank_locus
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (r : ℕ) : ContinuousOn (fun x => (data.normalGram x)⁻¹) {x | data.normalRank x = r} := by
  apply (continuousOn_dataNormalGram_on_rank_locus data hclean r).inv₀
  intro x _
  rw [VPSP.P2NSRSCleanStratumCompatibility.normalGram_eq_trueNormalGram data x]
  exact (normalGramFactor_submersionNormalRestriction_pos data.forward x).ne'

end
end VPSP.P2ConstantRankNormalGramContinuity

#print axioms VPSP.P2ConstantRankNormalGramContinuity.continuous_normalGramFactor
#print axioms VPSP.P2ConstantRankNormalGramContinuity.normalTransport_injective_at_base
#print axioms VPSP.P2ConstantRankNormalGramContinuity.normalTransport_range_eq_of_rank_eq
#print axioms VPSP.P2ConstantRankNormalGramContinuity.normalGram_eq_transport_quotient
#print axioms VPSP.P2ConstantRankNormalGramContinuity.continuousOn_normalGram_on_rank_locus
#print axioms VPSP.P2ConstantRankNormalGramContinuity.continuousOn_dataNormalGram_on_rank_locus
#print axioms VPSP.P2ConstantRankNormalGramContinuity.continuousOn_reciprocal_dataNormalGram_on_rank_locus
