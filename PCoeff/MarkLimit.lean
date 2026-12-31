module

public import PCoeff.Volumes
public import PCoeff.Cylinders

/-! # Hit probabilities as limits of finite cylinder probabilities -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Rare
open Pressure
variable {ι X Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {W : Window ι X} {ρ : ℝ}

theorem mark_limit (f : Y → X) (i : ℕ)
    (hρ : ρ ∈ Ioo (0:ℝ) 1) (h : ∀ j, μ.real (f ⁻¹' ambig W j i) ≤ ρ^j) :
    Tendsto (fun j ↦ μ.real (f ⁻¹' mark W j i))
      atTop (𝓝 (μ.real {y | W.hit (f y) i})) := by
  let s := {y | W.hit (f y) i}
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_add (μ.real s)
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun j ↦ measureReal_mono (Set.preimage_mono (mark_inc W i j))) (fun j ↦ ?_)
  have hh := measureReal_mono (μ:=μ) (Set.preimage_mono (f:=f) (mark_bound W i j))
  rw [Set.preimage_union] at hh
  exact hh.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (h j)))

end Rare

end PMix.Fixed
