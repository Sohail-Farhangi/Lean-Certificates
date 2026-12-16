module
public import Katznelson.AdmitMass

/-! Complete the joint distribution by adding independent Haar
mass on the unused part of each row. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal
namespace Cells.Slots
variable {δ α γ : ℝ} {k m : ℕ} {C : Cells δ k} {f : Fin m → Spin} (S : C.Slots γ f)

def extra (l : Fin m) : ℝ := 1/(m:ℝ) - ∑ i, S.coeff l i * C.weight i

theorem extra_nonneg (l : Fin m) : 0 ≤ S.extra l := sub_nonneg.mpr (S.capacity l)

theorem extra_sum : ∑ l, S.extra l = 1-γ := by
  have hm := S.pos
  simp only [extra,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_one_div,div_self (by positivity),sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.weights,mul_one]

def slice (l : Fin m) : Measure Spin :=
  (∑ i, Real.toNNReal (S.coeff l i) • C.partLaw i) + Real.toNNReal (S.extra l) • law

instance finite (l : Fin m) : IsFiniteMeasure (S.slice l) := by
  unfold slice
  infer_instance

theorem mass (l : Fin m) (E : Set Spin) :
    (S.slice l).real E = (∑ i, S.coeff l i * (C.partLaw i).real E) +
      S.extra l * law.real E := by
  rw [slice,measureReal_add_apply,massSum]
  simp only [measureReal_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,Real.coe_toNNReal _ (S.extra_nonneg l),
    Real.coe_toNNReal _ (S.coeff_nonneg l _)]

theorem marginal : ∑ l, S.slice l = law := by
  apply Measure.ext
  intro E _
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (∑ l, S.slice l).real E = law.real E
  rw [massSum]
  simp_rw [S.mass]
  rw [sum_add_distrib,← sum_mul,S.extra_sum,sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.total]
  ring

theorem bad (l : Fin m) :
    (S.slice l).real {y | δ ≤ dist (f l) y} ≤ S.extra l := by
  let E := {y | δ ≤ dist (f l) y}
  have hm : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
  rw [S.mass,sum_eq_zero,zero_add]
  · exact mul_le_of_le_one_right (S.extra_nonneg l) measureReal_le_one
  intro i _
  by_cases hl : l ∈ S.block i
  case neg => simp [coeff,hl]
  have he : E ∩ C.part i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hi⟩
    exact (C.close i y hi).not_ge (by rw [← S.join i l hl]; exact hy)
  unfold partLaw
  rw [measureReal_restrict_apply hm,he,measureReal_empty,mul_zero]

include S in
theorem coupled (hγ : 1-γ < α) : Coupled law f δ α := by
  refine ⟨S.slice,S.finite,fun l => ?_,S.marginal,?_⟩
  · rw [S.mass,probReal_univ,mul_one,extra]
    unfold weight
    ring
  exact lt_of_le_of_lt (sum_le_sum (fun l _ => S.bad l)) (by rw [S.extra_sum]; exact hγ)

end Cells.Slots

end Katznelson.Spacer
end
