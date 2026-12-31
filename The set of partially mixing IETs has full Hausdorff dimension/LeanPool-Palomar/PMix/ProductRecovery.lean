module

public import PMix.SingularSlice

/-! # Recovering the old product off the geometric diagonal

Keeping the old pair unchanged through the limiting past gives two conclusions:
the coarse product bound for the first mixing estimate and the null-event
condition used in the sharp estimate.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {ρ : CouplingSpace}
  {d : ℕ → X → ℝ} {α : ℝ}

namespace PastCoupling
variable (L : PastCoupling m ρ d)

theorem laws_old (a : ℕ) {Z : Set OldSquare} (hZ : MeasurableSet Z) :
    (L.laws a : Measure PastState) (Prod.fst ⁻¹' Z) = (ρ : Measure OldSquare) Z := by
  rw [L.laws_apply a (hZ.preimage measurable_fst)]
  exact L.old.measure_preimage hZ.nullMeasurableSet

theorem mean_old (W : Finset ℕ) (hw : W.Nonempty) :
    (lawMean L.laws W hw).map Prod.fst = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext Z hZ
  have h : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hw).ne'
  change ((lawMean L.laws W hw : Measure PastState).map Prod.fst) Z =
    (ρ : Measure OldSquare) Z
  rw [Measure.map_apply measurable_fst hZ]
  change ((W.card : ℝ≥0∞)⁻¹ • ∑ j ∈ W, (L.laws j : Measure PastState)) (Prod.fst ⁻¹' Z) = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    fun a ↦ L.laws_old a hZ, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _), one_mul]

theorem past_old {P : ProbabilityMeasure PastState} (hP : PastLimit L.laws P) :
    MeasurePreserving Prod.fst (P : Measure PastState) (ρ : Measure OldSquare) := by
  obtain ⟨W,hw,_,ht⟩ := hP
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
  simp only [fun j ↦ L.mean_old (W j) (hw j)] at hf
  exact ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure
    (show P.map Prod.fst = ρ from tendsto_nhds_unique hf tendsto_const_nhds)⟩

def ProductRecovery (α : ℝ) : Prop :=
  ∃ (P : ProbabilityMeasure PastState) (c : ℝ), PastLimit L.laws P ∧ α ≤ c ∧
    ∀ Z : Set OldSquare, MeasurableSet Z →
      (P : Measure PastState) (Z ×ˢ Ioi 0) = ENNReal.ofReal c * (μ.prod μ) Z

theorem recovers (h : L.ProductRecovery α) : L.Recovers := by
  obtain ⟨P,c,hP,_,hp⟩ := h
  refine ⟨P,hP,?_⟩
  intro Z hz hnull
  rw [hp Z hz, hnull, mul_zero]

theorem product_lower (h : L.ProductRecovery α) :
    ENNReal.ofReal α • μ.prod μ ≤ (ρ : Measure OldSquare) := by
  obtain ⟨P,c,hP,hc,hprod⟩ := h
  apply Measure.le_iff.mpr
  intro Z hZ
  have hs : Z ×ˢ (Ioi (0 : ℝ)) ⊆ Prod.fst ⁻¹' Z := fun _ hx ↦ hx.1
  have hl := (measure_mono (μ := (P : Measure PastState)) hs).trans_eq
    ((L.past_old hP).measure_preimage hZ.nullMeasurableSet)
  rw [hprod Z hZ] at hl
  rw [Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _).trans hl

end PastCoupling
end PMix
