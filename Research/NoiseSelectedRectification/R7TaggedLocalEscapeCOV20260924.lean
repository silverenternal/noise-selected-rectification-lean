import Research.NoiseSelectedRectification.R7SigmaFiniteExhaustionReassembly20260924
import Research.NoiseSelectedRectification.R7RawSquareOriginCOV20260924
namespace VPSP.R7TaggedLocalEscapeCOV20260924
open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7EscapeBranchJacobian20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7DirectLogWindowCOV20260924
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteNegativeBranchMap20260923
open VPSP.R7SigmaFiniteExhaustionReassembly20260924
noncomputable section

lemma candidate_as_prod (A:ℝ) :
 escapePositiveReference.withDensity (escapeSquareLogDensity A) =
 Measure.count.prod ((volume.restrict (Ioi 0)).withDensity (scalarEscapeSquareLogDensity A)) := by
  unfold escapePositiveReference escapeReference
  change ((Measure.count.prod volume).restrict (Set.univ ×ˢ Ioi 0)).withDensity (fun z : Bool × ℝ => scalarEscapeSquareLogDensity A z.2) = _
  rw [← Measure.prod_restrict]
  rw [Measure.restrict_univ]
  simpa using (prod_withDensity_right (α := Bool) (β := ℝ) (μ := Measure.count)
    (ν := volume.restrict (Ioi 0)) (g := scalarEscapeSquareLogDensity A)
    (measurable_scalarEscapeSquareLogDensity A)).symm

lemma tag_true_window_eq (A c:ℝ) :
 Measure.map (fun y : ℝ => (true,y)) ((volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c)) =
 ((escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict ({true} ×ˢ Ioc 0 c)) := by
 rw [candidate_as_prod]
 rw [← Measure.prod_restrict]
 have hi : Ioc (0:ℝ) c ∩ Ioi 0 = Ioc 0 c := by ext; simp
 have hright : ((volume.restrict (Ioi 0)).withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) =
      (volume.restrict (Ioc 0 c)).withDensity (scalarEscapeSquareLogDensity A) := by
   rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hi]
 rw [hright]
 rw [restrict_withDensity measurableSet_Ioc]
 rw [← Measure.dirac_prod]
 congr 1
 ext s hs
 rw [Measure.restrict_apply hs]
 by_cases h : true ∈ s
 · simp [Measure.dirac_apply_of_mem h, Measure.count_apply, h]
 · rw [Measure.dirac_apply]
   simp [h]

open VPSP.R7RawSquareOriginCOV20260924
lemma scalar_preimage_Ioc (A c x : ℝ) (hA:0<A) (hc:0<c) :
  escapeScalar A (squareMap x) ∈ Ioc 0 c ↔ squareMap x ∈ Ioc 0 (unescapeScalar A c) := by
  constructor
  · rintro ⟨hl, hu⟩
    have hxne : x ≠ 0 := by
      intro hx; subst x; norm_num [escapeScalar, squareMap] at hl
    have hxpos : 0 < squareMap x := by
      exact sq_pos_of_ne_zero hxne
    refine ⟨hxpos, ?_⟩
    have hcue : escapeScalar A (unescapeScalar A c) = c :=
      escapeScalar_unescape A c (ne_of_gt hA)
    rw [← hcue] at hu
    exact ((escapeScalar_strictMonoOn hA).le_iff_le hxpos (unescapeScalar_pos hA hc)).mp hu
  · rintro ⟨hl, hu⟩
    have hcue : escapeScalar A (unescapeScalar A c) = c :=
      escapeScalar_unescape A c (ne_of_gt hA)
    refine ⟨escapeScalar_pos hA hl, ?_⟩
    rw [← hcue]
    exact ((escapeScalar_strictMonoOn hA).le_iff_le hl (unescapeScalar_pos hA hc)).mpr hu

lemma sqsign_preim_window (A c : ℝ) (hA:0<A) (hc:0<c) :
 squareSignMap ⁻¹' ((escapeBaseMap A) ⁻¹' (Set.univ ×ˢ Ioc 0 c)) =
  (Ioi 0 ∩ squareMap ⁻¹' Ioc 0 (unescapeScalar A c)) ∪
  (Iio 0 ∩ squareMap ⁻¹' Ioc 0 (unescapeScalar A c)) := by
 ext x
 simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
   Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
 change escapeScalar A (squareMap x) ∈ Ioc 0 c ↔ _
 rw [scalar_preimage_Ioc A c x hA hc]
 constructor
 · rintro ⟨hx, hb⟩
   have hxne : x ≠ 0 := by
     intro h; subst x; simp [squareMap] at hx
   rcases lt_or_gt_of_ne hxne with hn | hp
   · exact Or.inr ⟨hn, hx, hb⟩
   · exact Or.inl ⟨hp, hx, hb⟩
 · rintro (h | h) <;> exact ⟨h.2.1,h.2.2⟩

lemma raw_restrict_window_split (A c:ℝ) (hA:0<A) (hc:0<c) :
  volume.restrict (squareSignMap ⁻¹' ((escapeBaseMap A) ⁻¹' (Set.univ ×ˢ Ioc 0 c))) =
  source (Ioc 0 (unescapeScalar A c)) + sourceNeg (Ioc 0 (unescapeScalar A c)) := by
  rw [sqsign_preim_window A c hA hc]
  unfold source sourceNeg
  apply Measure.restrict_union
  · exact Set.disjoint_left.2 (by
      intro x hp hn
      have hp' : 0 < x := hp.1
      have hn' : x < 0 := hn.1
      exact (not_lt_of_ge hp'.le) hn')
  · exact measurableSet_Iio.inter (measurableSet_Ioc.preimage measurable_squareMap)

lemma tagged_restrict_window_eq_split (A c:ℝ) (hA:0<A) (hc:0<c) :
  r7TaggedSquareSignReference.restrict ((escapeBaseMap A) ⁻¹' (Set.univ ×ˢ Ioc 0 c)) =
  Measure.map squareSignMap (source (Ioc 0 (unescapeScalar A c)) + sourceNeg (Ioc 0 (unescapeScalar A c))) := by
  unfold r7TaggedSquareSignReference
  rw [Measure.restrict_map measurable_squareSignMap
    ((measurable_escapeBaseMap A) ((MeasurableSet.univ : MeasurableSet (Set.univ : Set Bool)).prod measurableSet_Ioc))]
  rw [raw_restrict_window_split A c hA hc]

lemma map_escape_tagged_source_pos (A c:ℝ) (hA:0<A) (hc:0<c) :
 Measure.map (escapeBaseMap A) (Measure.map squareSignMap (source (Ioc 0 (unescapeScalar A c)))) =
 Measure.map (fun y : ℝ => (true,y)) ((volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c)) := by
 rw [Measure.map_map (measurable_escapeBaseMap A) measurable_squareSignMap]
 calc
  Measure.map (escapeBaseMap A ∘ squareSignMap) (source (Ioc 0 (unescapeScalar A c))) =
    Measure.map ((fun y : ℝ => (true,y)) ∘ (escapeScalar A ∘ squareMap))
      (source (Ioc 0 (unescapeScalar A c))) := by
      apply Measure.map_congr
      apply Filter.Eventually.mono
        (ae_restrict_mem (measurableSet_Ioi.inter
          (measurableSet_Ioc.preimage measurable_squareMap)))
      intro x hx
      simp [escapeBaseMap, squareSignMap, discreteSign, Real.sign_of_pos hx.1, escapeScalar]
  _ = Measure.map (fun y : ℝ => (true,y))
      (Measure.map (escapeScalar A ∘ squareMap) (source (Ioc 0 (unescapeScalar A c)))) :=
      (Measure.map_map (Measurable.prodMk measurable_const measurable_id)
       ((measurable_escapeScalar A).comp measurable_squareMap)).symm
  _ = _ := by rw [map_escapeScalar_comp_square_source_Ioc_eq A c hA hc]

lemma map_escape_tagged_source_neg (A c:ℝ) (hA:0<A) (hc:0<c) :
 Measure.map (escapeBaseMap A) (Measure.map squareSignMap (sourceNeg (Ioc 0 (unescapeScalar A c)))) =
 Measure.map (fun y : ℝ => (false,y)) ((volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c)) := by
 rw [Measure.map_map (measurable_escapeBaseMap A) measurable_squareSignMap]
 calc
  Measure.map (escapeBaseMap A ∘ squareSignMap) (sourceNeg (Ioc 0 (unescapeScalar A c))) =
    Measure.map ((fun y : ℝ => (false,y)) ∘ (escapeScalar A ∘ squareMap))
      (sourceNeg (Ioc 0 (unescapeScalar A c))) := by
      apply Measure.map_congr
      apply Filter.Eventually.mono
        (ae_restrict_mem (measurableSet_Iio.inter
          (measurableSet_Ioc.preimage measurable_squareMap)))
      intro x hx
      simp [escapeBaseMap, squareSignMap, discreteSign, Real.sign_of_neg hx.1, escapeScalar]
  _ = Measure.map (fun y : ℝ => (false,y))
      (Measure.map (escapeScalar A ∘ squareMap) (sourceNeg (Ioc 0 (unescapeScalar A c)))) :=
      (Measure.map_map (Measurable.prodMk measurable_const measurable_id)
       ((measurable_escapeScalar A).comp measurable_squareMap)).symm
  _ = _ := by rw [map_escapeScalar_comp_square_sourceNeg_Ioc_eq A c hA hc]

lemma tag_false_window_eq (A c:ℝ) :
 Measure.map (fun y : ℝ => (false,y)) ((volume.withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c)) =
 ((escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict ({false} ×ˢ Ioc 0 c)) := by
 rw [candidate_as_prod]
 rw [← Measure.prod_restrict]
 have hi : Ioc (0:ℝ) c ∩ Ioi 0 = Ioc 0 c := by ext; simp
 have hright : ((volume.restrict (Ioi 0)).withDensity (scalarEscapeSquareLogDensity A)).restrict (Ioc 0 c) =
      (volume.restrict (Ioc 0 c)).withDensity (scalarEscapeSquareLogDensity A) := by
   rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hi]
 rw [hright]
 rw [restrict_withDensity measurableSet_Ioc]
 rw [← Measure.dirac_prod]
 congr 1
 ext s hs
 rw [Measure.restrict_apply hs]
 by_cases h : false ∈ s
 · simp [Measure.dirac_apply_of_mem h, Measure.count_apply, h]
 · rw [Measure.dirac_apply]
   simp [h]

lemma candidate_window_split (A c:ℝ) :
 (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict (Set.univ ×ˢ Ioc 0 c) =
  (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict ({true} ×ˢ Ioc 0 c) +
  (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict ({false} ×ˢ Ioc 0 c) := by
  rw [show (Set.univ : Set Bool) ×ˢ Ioc 0 c = ({true} ×ˢ Ioc 0 c) ∪ ({false} ×ˢ Ioc 0 c) by
    ext ⟨b, y⟩
    cases b <;> simp]
  exact Measure.restrict_union (Set.disjoint_left.2 (by
    rintro ⟨b, y⟩ ht hf
    cases b
    · simp only [Set.mem_prod, Set.mem_singleton_iff] at ht hf
      exact Bool.noConfusion ht.1
    · simp only [Set.mem_prod, Set.mem_singleton_iff] at ht hf
      exact Bool.noConfusion hf.1))
    ((MeasurableSet.singleton false).prod measurableSet_Ioc)

lemma local_eq_of_pos (A c:ℝ) (hA:0<A) (hc:0<c) :
 Measure.map (escapeBaseMap A)
   (r7TaggedSquareSignReference.restrict ((escapeBaseMap A) ⁻¹' (Set.univ ×ˢ Ioc 0 c))) =
 (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict (Set.univ ×ˢ Ioc 0 c) := by
 rw [tagged_restrict_window_eq_split A c hA hc]
 rw [Measure.map_add _ _ measurable_squareSignMap]
 rw [Measure.map_add _ _ (measurable_escapeBaseMap A)]
 rw [map_escape_tagged_source_pos A c hA hc, map_escape_tagged_source_neg A c hA hc]
 rw [tag_true_window_eq A c, tag_false_window_eq A c]
 exact (candidate_window_split A c).symm

theorem fullTransport (A:ℝ) (hA:0<A) : R7PositiveWindowTransport A where
 hA := hA
 local_eq := by
   intro n
   cases n with
   | zero => simp [positiveEscapeWindow]
   | succ n =>
     exact local_eq_of_pos A (Nat.succ n : ℝ) hA (by positivity)

lemma global (A:ℝ) (hA:0<A) :
 Measure.map (escapeBaseMap A) r7TaggedSquareSignReference =
 escapePositiveReference.withDensity (escapeSquareLogDensity A) :=
 R7PositiveWindowTransport.global_escape_base_cov (fullTransport A hA)
end
end VPSP.R7TaggedLocalEscapeCOV20260924

#print axioms VPSP.R7TaggedLocalEscapeCOV20260924.fullTransport
#print axioms VPSP.R7TaggedLocalEscapeCOV20260924.global
