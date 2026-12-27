module
public import Revision.AJLimit
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! A one-coordinate approximation estimate uniform over all couplings with the specified marginal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining

variable {Z : Process}

theorem read_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (h : Measurable f) (c : ℝ) (hb : ∀ x, ‖f x‖ ≤ c) : Integrable f μ :=
  (MemLp.of_bound (p:=1) h.aestronglyMeasurable c (ae_of_all _ hb)).integrable le_rfl

theorem error {ν : ProbabilityMeasure (Path Z)} {p : Poly}
    (hm : ν.map (fun z => z p) = law Z)
    {H : Path Z → ℂ} (hH : Measurable H)
    {c : ℝ} (hc : 0 < c) (hb : ∀ z, ‖H z‖ ≤ c)
    (f g : Signal Z) :
    dist (∫ z, H z * f (z p) ∂(ν : Measure (Path Z)))
      (∫ z, H z * g (z p) ∂(ν : Measure (Path Z))) ≤
        c * ∫ y, ‖f y - g y‖ ∂Z.μ := by
  let μ := (ν : Measure (Path Z))
  have hp : MeasurePreserving (fun z : Path Z => z p) μ Z.μ :=
    ⟨measurable_pi_apply _,congrArg ProbabilityMeasure.toMeasure hm⟩
  have ht (a : Signal Z) : Integrable (fun z => H z * a (z p)) μ := by
    obtain ⟨d,hd⟩ := a.bound
    refine read_int (hH.mul (a.meas.comp hp.measurable)) (c*d) fun z => ?_
    exact (norm_mul _ _).trans_le (mul_le_mul (hb z) (hd _) (norm_nonneg _) hc.le)
  have hi : Integrable (fun y => ‖f y - g y‖) Z.μ :=
    (((f.mem 1).integrable le_rfl).sub ((g.mem 1).integrable le_rfl)).norm
  have he := integral_map hp.measurable.aemeasurable
    (f:=fun y => ‖f y-g y‖) (μ:=μ) (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [dist_eq_norm,← integral_sub (ht f) (ht g),he,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul c)
  filter_upwards with z
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

end Joining

end Katznelson.Lifting.Averaging
end
