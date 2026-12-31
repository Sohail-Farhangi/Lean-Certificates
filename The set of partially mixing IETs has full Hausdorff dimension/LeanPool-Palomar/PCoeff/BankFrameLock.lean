module

public import PCoeff.BankFrame
public import PCoeff.BankTracking

/-! # Charging the full comparison along a path -/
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


theorem Frame.locks_at (c : Frame D T p x z f s) (h : Walk p l r) (hw : Widths l x y)
    (hd : 0 < D) (ht : 0 < T)
    (ha : high D T r y (height r (undo l z)) i) (hi : Ends r i j) :
    multiple r (undo l f) i := by
  have hp := h.valid c.valid
  have hx := (h.width_iff.mp hw).1
  have hz := c.positive_at h
  have h₀ := hz i
  obtain ⟨h₁,h₂⟩ := ha.traits hp hd ht (c.safe_at h hw ht)
  have h₃ := h₁.le.trans (end_bound hp hd ha.1 hi)
  have h₄ := ha.2
  rw [h₂,cap] at h₄
  let Q := T * (k*D) / height r (undo l z) i
  have heq : Q * height r (undo l z) i = T * (k*D) := div_mul_cancel₀ _ h₀.ne'
  have he : volumeLoss p x f s < (y i - |s| - 2*Q) * height r (undo l z) i := by
    linarith only [h₄,heq,c.charge,mul_nonneg (abs_nonneg s) ht.le,
      mul_le_mul_of_nonneg_right c.step h₀.le]
  obtain ⟨t,hg,ha,hb⟩ := inner_witness h c.valid hw c.unit c.small h₀
    (show 0 ≤ Q by unfold Q; positivity) he
  obtain ⟨U,hu,hf,he⟩ := hg.2.2
  have hh : cost (height r (undo l z)) U * |r.jump y i| ≤ Q * height r (undo l z) i := by
    rw [cost,roof_eq hp he,heq]
    exact mul_le_mul (c.short_at h) h₃ (abs_nonneg _) ht.le
  have hi := monotone_word hp hx hz hf (i:=i)
    (by linarith only [hh,mul_le_mul_of_nonneg_right ha (hz i).le])
    (by linarith only [hh,mul_lt_mul_of_pos_right hb (hz i)])
  refine ⟨U.length,List.length_pos_iff.mpr hu,?_⟩
  change row r (vector U - undo l f) = 0 at he
  rw [hi,map_sub,map_smul,sub_eq_zero] at he
  exact he.symm

theorem Frame.tracking (c : Frame D T p x z f s) (hd : 0 < D) (ht : 0 < T) :
    Tracking D T p x z f := by
  have hc : ∀ {q l y}, Walk p l q → Widths l x y →
      Current D T q y (undo l z) (undo l f) := by
    intro q l y h hw
    exact ⟨h.valid c.valid,(h.width_iff.mp hw).1,c.positive_at h,c.safe_at h hw ht,
      c.locks_at h hw hd ht⟩
  refine ⟨?_,hc⟩
  simpa [undo,product] using hc (.nil p) (show Widths [] x x from ⟨c.unit.1,rfl⟩)

end Bank

end Traverse
end PMix.Fixed
