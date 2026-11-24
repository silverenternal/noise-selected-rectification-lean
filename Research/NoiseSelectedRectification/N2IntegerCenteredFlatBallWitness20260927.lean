import Research.NoiseSelectedRectification.N2FlatBallGaussianSelectedTail20260927

/-! An explicit noncompact, countable flat ball-source witness: integer
zero-line centers with radius two cover every zero-line point. The resulting
least-index selected cells obey the genuine Gaussian-normalized tail theorem.
-/

namespace VPSP.N2IntegerCenteredFlatBallWitness20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open VPSP.N2FlatBallIncidenceLocalization20260927
open VPSP.N2FlatBallGaussianSelectedTail20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

def integerCenter (n : ℕ) : ℝ := (Equiv.intEquivNat.symm n : ℝ)

def integerRadius (_n : ℕ) : ℝ := 2

/-- The entire noncompact zero line is covered by the explicit countable
source balls, with no nonescape or chosen-source premise. -/
theorem integerCenteredFlatBalls_cover_zeroLine (s : ℝ) :
    ((0 : ℝ), s) ∈ ⋃ n, flatBallSource integerCenter integerRadius n := by
  let z : ℤ := ⌊s⌋
  let n : ℕ := Equiv.intEquivNat z
  have hz : integerCenter n = (z : ℝ) := by
    simp [integerCenter, n]
  have hlow : (z : ℝ) ≤ s := Int.floor_le s
  have hhigh : s < (z : ℝ) + 1 := Int.lt_floor_add_one s
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change dist ((0 : ℝ), s) (0, integerCenter n) < integerRadius n
  rw [hz, Prod.dist_eq]
  simp only [dist_self, integerRadius, Real.dist_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  rw [max_eq_right (sub_nonneg.mpr hlow)]
  linarith

/-- The literal zero fibre of `F(a,t)=a` is unbounded. -/
theorem flatZeroFibre_not_bounded : ¬ Bornology.IsBounded flatZeroFibre := by
  intro hbounded
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbounded.image_snd
  have hCzero : (0 : ℝ) ≤ C := by
    have h := hC ⟨((0 : ℝ), (0 : ℝ)), rfl, rfl⟩
    simpa using h
  have hlarge := hC ⟨((0 : ℝ), C + 1), rfl, rfl⟩
  change dist (C + 1) 0 ≤ C at hlarge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ C + 1)] at hlarge
  linarith

/-- A fully explicit countable noncompact model with no assumed incidence
charge: the genuine standard product Gaussian selected-tail likelihood is
uniformly negligible after rank-one normalization. -/
theorem exists_eventual_integerCentered_flatBall_standardGaussian_selectedTail
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (flatBallCell integerCenter integerRadius) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta :=
  exists_eventual_flatBall_standardGaussian_selectedTail
    integerCenter integerRadius integerCenteredFlatBalls_cover_zeroLine heta

end
end VPSP.N2IntegerCenteredFlatBallWitness20260927

#print axioms VPSP.N2IntegerCenteredFlatBallWitness20260927.integerCenteredFlatBalls_cover_zeroLine
#print axioms VPSP.N2IntegerCenteredFlatBallWitness20260927.flatZeroFibre_not_bounded
#print axioms VPSP.N2IntegerCenteredFlatBallWitness20260927.exists_eventual_integerCentered_flatBall_standardGaussian_selectedTail
