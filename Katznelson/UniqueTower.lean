module
public import Katznelson.Integration

/-! Proposition 12.1. The two laws are compared on the ambient
space of all names. Their pushforwards determine them because the
subset is closed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal
namespace Chain
variable (C : Chain) {μ ν : ProbabilityMeasure C.omegaSpace}

theorem same_avg (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν)
    {F : C.Names → ℝ} (hF : Continuous F) :
    (∫ p, F p.val ∂(μ : Measure C.omegaSpace)) =
    ∫ p, F p.val ∂(ν : Measure C.omegaSpace) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (p : C.Names) : |F p| ≤ B := by simpa using hB p (Set.mem_univ _)
  have hB' := (abs_nonneg _).trans (hb (C.sample 0 0 1))
  by_contra hh
  let d := |(∫ p, F p.val ∂(μ : Measure C.omegaSpace)) -
      ∫ p, F p.val ∂(ν : Measure C.omegaSpace)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hh)
  obtain ⟨k,hk⟩ := C.window hF (show 0 < d/8 by positivity)
  obtain ⟨j,hj,he⟩ := C.small_above k (show 0 < d/(8*(2*B+1)) by positivity)
  have h0 : 0 < ((C.A j).T:ℝ) := by exact_mod_cast (C.A j).pos
  have hc := mul_left_cancel₀ h0.ne'
    ((C.residue_integral hμ j (C.baseline F j)).trans
      (C.residue_integral hν j _).symm)
  have h₁ := C.transfer_int hμ hF hb (by positivity) (hk j hj)
  have h₂ := C.transfer_int hν hF hb (by positivity) (hk j hj)
  rw [← hc,abs_sub_comm] at h₂
  have h₃ : d ≤ d/8+C.cost j*(2*B)+(d/8+C.cost j*(2*B)) :=
    (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have he' := (lt_div_iff₀ (by positivity)).mp ((C.cost_le j).trans_lt he)
  linarith only [h₃,he',hd,C.cost_pos j]

theorem single (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  exact C.same_avg hμ hν f.continuous

/-- Proposition 12.1 for every tower with the stated uniform input controls. -/
theorem unique : ∃! μ, C.system.InvariantLaw μ := by
  obtain ⟨μ,hμ⟩ := C.system.invariant_exists
  exact ⟨μ,hμ,fun _ h => C.single h hμ⟩

end Chain

end Katznelson.Tower
end
