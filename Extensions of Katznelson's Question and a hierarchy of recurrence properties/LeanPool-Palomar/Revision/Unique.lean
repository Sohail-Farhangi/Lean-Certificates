module
public import Revision.Transfer

/-! Uniqueness follows by comparing any two laws with the same finite Haar average. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
open MeasureTheory
instance baseMetric (P : Periods) : MetrizableSpace P.Base :=
  (IsEmbedding.subtypeVal (X := P.Ambient)).metrizableSpace
namespace Scheme
variable (C : Scheme G)

variable {μ ν : ProbabilityMeasure C.X}

theorem same_avg (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν)
    {F : C.X → ℝ} (hF : Continuous F) :
    (∫ p, F p ∂(μ : Measure C.X)) =
    ∫ p, F p ∂(ν : Measure C.X) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (p : C.X) : |F p| ≤ B := by simpa using hB p (Set.mem_univ _)
  have hB' := (abs_nonneg _).trans (hb (0,1))
  by_contra hh
  let d := |(∫ p, F p ∂(μ : Measure C.X)) -
      ∫ p, F p ∂(ν : Measure C.X)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hh)
  obtain ⟨j,hj,he⟩ := ((C.control hF (show 0 < d/8 by positivity)).and
    (C.small.eventually (gt_mem_nhds (show 0 < d/(8*(2*B+1)) by positivity)))).exists
  have h0 : 0 < ((C.P.T j):ℝ) := by exact_mod_cast (C.P.pos j)
  have hc := mul_left_cancel₀ h0.ne'
    ((C.residue_integral hμ j (C.baseline F j)).trans
      (C.residue_integral hν j _).symm)
  have h₁ := C.transfer_int hμ hF hb (by positivity) hj
  have h₂ := C.transfer_int hν hF hb (by positivity) hj
  rw [← hc,abs_sub_comm] at h₂
  have h₃ : d ≤ d/8+C.cost j*(2*B)+(d/8+C.cost j*(2*B)) :=
    (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have he' := (lt_div_iff₀ (by positivity)).mp ((C.cost_le j).trans_lt he)
  linarith only [h₃,he',hd,C.cost_pos j]

theorem single (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact C.same_avg hμ hν f.continuous

/-- Uniqueness on the whole skew product. -/
theorem unique : ∃! μ, C.system.InvariantLaw μ := by
  obtain ⟨μ,hμ⟩ := C.system.invariant_exists
  exact ⟨μ,hμ,fun _ h => C.single h hμ⟩



end Scheme

end Katznelson.Drive
end
