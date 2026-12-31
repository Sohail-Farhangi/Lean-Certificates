module

public import PCoeff.BankWitness
public import PCoeff.BankAfter

/-! # A comparison measured on the initial, normalized section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


structure Frame (D T : ℝ) (p : Rows (Fin k)) (x z f : Fin k → ℝ) (s : ℝ) : Prop where
  valid : p.Valid
  unit : Normalized x
  positive : ∀ i, 0 < height p z i
  small : ∀ i, height p z i ≤ 1
  short : height p z ⬝ᵥ f ≤ T
  step : |s| ≤ D
  charge : volumeLoss p x f s ≤ (D - |s|) * T

theorem Frame.positive_at (c : Frame D T p x z f s) (h : Walk p l r) :
    ∀ i, 0 < height r (undo l z) i := by
  rw [undo_height h c.valid]
  exact fun i ↦ (c.positive i).trans_le (increase l _ c.positive i)

theorem Frame.short_at (c : Frame D T p x z f s) (h : Walk p l r) :
    height r (undo l z) ⬝ᵥ undo l f ≤ T := by
  rw [undo_height h c.valid,← dotProduct_mulVec,cancel h]
  exact c.short

theorem Frame.safe_at (c : Frame D T p x z f s) (h : Walk p l r) (hw : Widths l x y)
    (ht : 0 < T) : Safe D T y (height r (undo l z)) := by
  refine ⟨c.positive_at h,?_⟩
  intro i hi
  by_contra! hn
  have he : volumeLoss p x f s < (y i - |s| - 2*0) * height r (undo l z) i := by
    rw [mul_zero,sub_zero]
    exact c.charge.trans_lt ((mul_lt_mul_of_pos_right (show D - |s| < y i - |s| by linarith only [hi]) ht).trans_le
      (mul_le_mul_of_nonneg_left hn.le (sub_nonneg.mpr (c.step.trans hi.le))))
  obtain ⟨t,hg,h₁,h₂⟩ := inner_witness h c.valid hw c.unit c.small (c.positive_at h i) le_rfl he
  have hp := h.valid c.valid
  have hx := (h.width_iff.mp hw).1
  have ha : first s t ∈ piece r.top y i := by
    rw [add_zero] at h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨U,hu,hm,hf⟩ := hg.2.2
  have hu' := c.short_at h
  rw [← roof_eq hp hf] at hu'
  cases U with
  | nil => contradiction
  | cons j U =>
    rw [follows] at hm
    obtain rfl := piece_unique hx ha hm.1 (hp.2.2 i).1 (hp.2.2 j).1
    change cost (height r (undo l z)) (i::U) ≤ T at hu'
    rw [show i::U = [i]++U from rfl,cost_add,cost_one] at hu'
    exact hn.not_ge ((le_add_of_nonneg_right (cost_nn (c.positive_at h) _)).trans hu')

end Bank

end Traverse
end PMix.Fixed
