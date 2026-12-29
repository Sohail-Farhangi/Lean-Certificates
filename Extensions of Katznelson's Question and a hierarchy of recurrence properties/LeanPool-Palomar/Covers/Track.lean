module
public import Katznelson.Cost
public import Covers.Preserving

/-! A uniform mass bound at a moving point is closed in the parameter and the law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

open scoped ENNReal

variable {X Y P : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    [TopologicalSpace P] {f : X → Y} {g : P → Y}

theorem track_fixed (hf : Continuous f) (hg : Continuous g) (δ : ℝ≥0∞) :
    IsClosed {z : P × ProbabilityMeasure X | (z.2:Measure X) {x | f x ≠ g z.1} ≤ δ} := by
  let _ := metrizableSpaceMetric Y
  let H (U : Set Y) := {z : P × ProbabilityMeasure X | g z.1 ∈ closure U} ∪
    {z | (z.2:Measure X) (f ⁻¹' U) ≤ δ}
  have hc (U : Set Y) (h : IsOpen U) : IsClosed (H U) :=
    (isClosed_closure.preimage (hg.comp continuous_fst)).union
      (((law_lsc (h.preimage hf)).isClosed_preimage δ).preimage continuous_snd)
  convert (isClosed_iInter fun U => isClosed_iInter (hc U)) using 1
  ext z
  constructor
  · intro h
    refine mem_iInter₂.mpr fun U _ => or_iff_not_imp_left.mpr fun he => ?_
    refine (measure_mono ?_).trans h
    intro x hx e
    exact he (show g z.1 ∈ closure U by rw [← e]; exact subset_closure hx)
  intro h
  let U (i : ℕ) := {y | 1 / ((i:ℝ)+1) < dist y (g z.1)}
  have hm : Monotone (fun i => f ⁻¹' U i) := by
    intro i j he x hx
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right he 1)) hx

  have he : {x | f x ≠ g z.1} = ⋃ i, f ⁻¹' U i := by
    ext x
    refine ⟨fun hx => ?_,fun hx he => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr (show f x ≠ g z.1 from hx))
      exact mem_iUnion.mpr ⟨n,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    change 1 / ((i:ℝ)+1) < dist (f x) (g z.1) at hi
    rw [he,dist_self] at hi
    exact hi.not_ge (by positivity)
  change (z.2:Measure X) {x | f x ≠ g z.1} ≤ δ
  rw [he,hm.measure_iUnion]
  apply iSup_le
  intro i
  have ho : IsOpen (U i) := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  apply (mem_iInter₂.mp h (U i) ho).resolve_left
  intro hz
  have hs : closure (U i) ⊆ {y | 1/((i:ℝ)+1) ≤ dist y (g z.1)} :=
    closure_minimal (fun y hy => (show 1/((i:ℝ)+1) < dist y (g z.1) from hy).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hh : 1/((i:ℝ)+1) ≤ dist (g z.1) (g z.1) := hs hz
  rw [dist_self] at hh
  exact hh.not_gt (by positivity)

end Katznelson.Eleven
end
