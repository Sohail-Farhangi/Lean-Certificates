module
public import Revision.WUpper

/-! Uniform bounds control both orbit averages and space averages. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem avg_lip (g h : C(X,ℝ)) (x : X) (n : ℕ) :
    dist (avg T g x n) (avg T h x n) ≤ dist g h := by
  rw [dist_eq_norm,dist_eq_norm,avg,avg,← mul_sub,← Finset.sum_sub_distrib,norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), ‖g-h‖ := Finset.sum_le_sum fun i _ => (g-h).norm_coe_le_norm _
    _ = _ := by simp [nsmul_eq_mul]

theorem int_lip (g h : C(X,ℝ)) (ν : ProbabilityMeasure X) :
    dist (∫ x, g x ∂(ν : Measure X)) (∫ x, h x ∂(ν : Measure X)) ≤ dist g h := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (ν : Measure X)) (f := fun x => g x - h x)
    (ae_of_all _ fun x => (g-h).norm_coe_le_norm x)

end Generic

end Katznelson.Lifting
end
