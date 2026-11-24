import Research.NoiseSelectedRectification.P1CountablePlanarTubeMass

/-!
# Physical subcell limit middleware

The certified allocation retains measurable tangent subcells rather than the
full physical rectangle used by the local DCT theorem.  This file isolates
the exact analytic bridge needed to pass from that full-rectangle limit to a
subcell: provide a literal decomposition into the selected subcell and a
remainder, together with a normalized vanishing estimate for the remainder.
No geometric identification of the remainder is hidden here.
-/

namespace VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925

open Filter MeasureTheory Set Topology

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A normalized full-set limit descends to a selected measurable subcell
once the complementary piece has normalized mass tending to zero.  The
decomposition equality is intentionally an explicit premise: callers must
prove it for their actual allocation cell and remainder. -/
theorem tendsto_normalized_setIntegral_of_remainder
    (S A R : Set α) (f : ℝ → α → ℝ) (scale : ℝ → ℝ)
    (L : ℝ) {l : Filter ℝ}
    (hdecomp : ∀ ε, (∫ x in S, f ε x ∂μ) =
      (∫ x in A, f ε x ∂μ) + (∫ x in R, f ε x ∂μ))
    (hfull : Tendsto (fun ε =>
      (∫ x in S, f ε x ∂μ) / scale ε) l (𝓝 L))
    (hrem : Tendsto (fun ε =>
      (∫ x in R, f ε x ∂μ) / scale ε) l (𝓝 0)) :
    Tendsto (fun ε => (∫ x in A, f ε x ∂μ) / scale ε) l (𝓝 L) := by
  have hsub : Tendsto (fun ε =>
      (∫ x in S, f ε x ∂μ) / scale ε -
        (∫ x in R, f ε x ∂μ) / scale ε) l (𝓝 (L - 0)) :=
    hfull.sub hrem
  have hsub' : Tendsto (fun ε =>
      (∫ x in S, f ε x ∂μ) / scale ε -
        (∫ x in R, f ε x ∂μ) / scale ε) l (𝓝 L) := by
    simpa using hsub
  apply hsub'.congr'
  filter_upwards [Filter.Eventually.of_forall (fun ε => hdecomp ε)] with ε hε
  rw [hdecomp]
  ring

/-- The same bridge in the common small-noise notation, where the scale is a
power of the noise parameter.  Keeping this wrapper explicit makes later
allocation proofs readable while preserving the remainder obligation. -/
theorem tendsto_normalized_setIntegral_pow_of_remainder
    (S A R : Set α) (f : ℝ → α → ℝ) (k : ℕ) (L : ℝ)
    {l : Filter ℝ}
    (hdecomp : ∀ ε, (∫ x in S, f ε x ∂μ) =
      (∫ x in A, f ε x ∂μ) + (∫ x in R, f ε x ∂μ))
    (hfull : Tendsto (fun ε =>
      (∫ x in S, f ε x ∂μ) / ε ^ k) l (𝓝 L))
    (hrem : Tendsto (fun ε =>
      (∫ x in R, f ε x ∂μ) / ε ^ k) l (𝓝 0)) :
    Tendsto (fun ε => (∫ x in A, f ε x ∂μ) / ε ^ k) l (𝓝 L) := by
  exact tendsto_normalized_setIntegral_of_remainder S A R f
    (fun ε => ε ^ k) L hdecomp hfull hrem

/-- Geometric form of the bridge.  The explicit decomposition premise in the
previous theorem follows from a measurable almost-everywhere disjoint union
when both pieces are integrable. -/
theorem tendsto_normalized_setIntegral_of_union_remainder
    (S A R : Set α) (f : ℝ → α → ℝ) (scale : ℝ → ℝ)
    (L : ℝ) {l : Filter ℝ}
    (hunion : S = A ∪ R)
    (hdisj : AEDisjoint μ A R)
    (hRnull : ∀ ε : ℝ, NullMeasurableSet R μ)
    (hAint : ∀ ε : ℝ, IntegrableOn (f ε) A μ)
    (hRint : ∀ ε : ℝ, IntegrableOn (f ε) R μ)
    (hfull : Tendsto (fun ε =>
      (∫ x in S, f ε x ∂μ) / scale ε) l (𝓝 L))
    (hrem : Tendsto (fun ε =>
      (∫ x in R, f ε x ∂μ) / scale ε) l (𝓝 0)) :
    Tendsto (fun ε => (∫ x in A, f ε x ∂μ) / scale ε) l (𝓝 L) := by
  apply tendsto_normalized_setIntegral_of_remainder S A R f scale L ?_ hfull hrem
  intro ε
  rw [hunion, setIntegral_union₀ hdisj (hRnull ε) (hAint ε) (hRint ε)]

end
end VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925

#print axioms VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925.tendsto_normalized_setIntegral_of_remainder
#print axioms VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925.tendsto_normalized_setIntegral_pow_of_remainder
#print axioms VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925.tendsto_normalized_setIntegral_of_union_remainder
