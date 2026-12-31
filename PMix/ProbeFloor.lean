module

public import PMix.ProbeOpen
public import PMix.ChartDelay

/-! # Stability of tests off the boundary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem lower_tendsto {s y : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop atTop)
    (hy : Tendsto y atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun j ↦ (s j)⁻¹*(⌊s j*y j⌋₊:ℝ)) atTop (𝓝 a) := by
  have hl := hy.sub hs.inv_tendsto_atTop
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hy ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with j hj
    rw [le_inv_mul_iff₀ hj,mul_sub,Pi.inv_apply,mul_inv_cancel₀ hj.ne']
    linarith only [Nat.lt_floor_add_one (s j*y j)]
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hy.eventually (Ici_mem_nhds ha)]
    with j hj h
  rw [inv_mul_le_iff₀ hj]
  exact Nat.floor_le (mul_nonneg hj.le h)

theorem fixed_event {Y : Type*} [TopologicalSpace Y] {s : Set Y} {a : Y} {f : ℕ → Y}
    (ha : a ∉ frontier s) (hf : Tendsto f atTop (𝓝 a)) :
    ∀ᶠ j in atTop, f j ∈ s ↔ a ∈ s := by
  by_cases h : a ∈ closure s
  · have hi : a ∈ interior s := by_contra fun he ↦ ha ⟨h,he⟩
    filter_upwards [hf.eventually (mem_interior_iff_mem_nhds.mp hi)] with j hj
    exact iff_of_true hj (interior_subset hi)
  filter_upwards [hf.eventually (isClosed_closure.isOpen_compl.mem_nhds h)] with j hj
  exact iff_of_false (fun he ↦ hj (subset_closure he)) (fun he ↦ h (subset_closure he))

end PMix.Reversal
