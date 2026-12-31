module

public import PCoeff.GateDuration
public import PCoeff.LineageFit

/-! # One-sided growth bounds on an arbitrary pair of heights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {u w : ℕ} {ω : ℕ → ι} {h : Row k}

theorem compare (hg : ∀ i, Admissible δ (A i)) (hs : ∀ i, Stretch B (A i))
    (hh : Direction δ h) (t : ℝ) (u w : ℕ) :
    |t| * total (height A h ω u) ≤ |t| * total (height A h ω w) * B^(u-w) := by
  have hd (b) : Direction δ (height A h ω b) := hh.image (Admissible.words hg _)
  rcases le_total u w with hw|hw
  · rw [Nat.sub_eq_zero_of_le hw,pow_zero,mul_one]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [height_add]
    exact mul_le_mul_of_nonneg_left
      ((Admissible.words hg _).inc (hd u).nonneg) (abs_nonneg _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  have he := (Stretch.words hg hs (segment ω w d)).grows _ (hd w).nonneg
  rw [seg_len] at he
  rw [height_add,Nat.add_sub_cancel_left,mul_assoc,mul_comm _ (B^d)]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end PMix.Window.Gate
