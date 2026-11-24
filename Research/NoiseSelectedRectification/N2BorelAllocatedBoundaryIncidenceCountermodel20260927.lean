import Mathlib

/-! A minimal Borel physical-allocation countermodel for replacing the
finite-noise curved-cell occupancy by its allocated zero section. This is a
generic allocation model, not a claim about the canonical NSR-S selector. -/

namespace VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927

open Set MeasureTheory

noncomputable section

def laterCell : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

def zeroFibre : Set (ℝ × ℝ) := {p | p.1 = 0}

def earlierZeroCell : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1}

theorem laterCell_measurable : MeasurableSet laterCell := by
  exact measurableSet_Ioo.prod measurableSet_Ioo

theorem earlierZeroCell_measurable : MeasurableSet earlierZeroCell := by
  have hfirst : MeasurableSet {p : ℝ × ℝ | p.1 = 0} := by
    exact measurableSet_eq_fun measurable_fst measurable_const
  have hsecond : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 1} :=
    measurableSet_Ioo.preimage measurable_snd
  change MeasurableSet ({p : ℝ × ℝ | p.1 = 0} ∩
    {p : ℝ × ℝ | p.2 ∈ Ioo 0 1})
  exact hfirst.inter hsecond

theorem earlierZeroCell_disjoint_laterCell : Disjoint earlierZeroCell laterCell := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp0 : p.1 = 0 := hp.1
  have hq0 : 0 < p.1 := hq.1.1
  linarith

/-- The later physical cell has no allocated zero section. -/
theorem laterCell_zeroSection_empty : laterCell ∩ zeroFibre = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  intro h
  have hpos : 0 < p.1 := h.1.1.1
  have hz : p.1 = 0 := h.2
  linarith

/-- Its closure nevertheless meets the same zero fibre. -/
theorem laterCell_closure_zeroTrace_nonempty :
    (closure laterCell ∩ zeroFibre).Nonempty := by
  refine ⟨((0 : ℝ), (1 / 2 : ℝ)), ?_⟩
  constructor
  · change ((0 : ℝ), (1 / 2 : ℝ)) ∈ closure (Ioo 0 1 ×ˢ Ioo 0 1)
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  · rfl

/-- At every positive noise scale the later cell carries positive physical
Gaussian likelihood, despite its empty allocated zero section. -/
theorem laterCell_gaussianLikelihood_pos (epsilon : ℝ) (_hepsilon : 0 < epsilon) :
    0 < ∫⁻ p in laterCell,
      ENNReal.ofReal (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))
        ∂(volume : Measure (ℝ × ℝ)) := by
  have hmeas : Measurable
      (fun p : ℝ × ℝ => ENNReal.ofReal
        (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) := by fun_prop
  rw [setLIntegral_pos_iff hmeas]
  have hsupport : Function.support
      (fun p : ℝ × ℝ => ENNReal.ofReal
        (Real.exp (-(p.1 ^ 2) / (2 * epsilon ^ 2)))) = univ := by
    ext p
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [hsupport, univ_inter]
  exact (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume
    ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num [laterCell]⟩

end
end VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927

#print axioms VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927.laterCell_zeroSection_empty
#print axioms VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927.earlierZeroCell_measurable
#print axioms VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927.laterCell_closure_zeroTrace_nonempty
#print axioms VPSP.N2BorelAllocatedBoundaryIncidenceCountermodel20260927.laterCell_gaussianLikelihood_pos
