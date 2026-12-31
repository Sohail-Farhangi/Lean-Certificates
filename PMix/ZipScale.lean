module

public import PMix.ZipInitial
public import PMix.ZipWalk

/-! # Reversal chart after a change of scales -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

def scaled (H : Motion X) (c : ℝ) : Motion X where
  move t := H.move (c*t)
  zero x := by rw [mul_zero,H.zero]
  add a b x := by rw [mul_add,H.add]

def represent (P : ℝ → ℝ → X) (c : ℝ) (x y : ℝ) := P (c*x) (c⁻¹*y)

variable {α : Type*} [DecidableEq α] {p : Rows α} {x a : α → ℝ} {c : ℝ}

theorem roof_smul (p : Rows α) (c : ℝ) (a : α → ℝ) :
    roof p (c • a) = c • roof p a := by
  ext i
  simp only [roof,L,R,position_smul,Pi.smul_apply,smul_eq_mul,mul_sub]

theorem West.rescale {x y : ℝ} (hc : 0 < c)
    (hw : West H P (c*d) (c*x) (c⁻¹*y)) :
    West (scaled H c) (represent P c) d x y := by
  intro u hu
  have h := hw (c*u) ⟨mul_pos hc hu.1,mul_le_mul_of_nonneg_left hu.2 hc.le⟩
  change H.move (c * -u) (P (c*x) (c⁻¹*y)) = P (c*(x-u)) _
  rw [mul_neg,mul_sub]
  exact h

theorem stretch {x y : ℝ} (hc : 0 < c) (hy : y ∈ Ico 0 x) :
    c*y ∈ Ico 0 (c*x) :=
  ⟨mul_nonneg hc.le hy.1,mul_lt_mul_of_pos_left hy.2 hc⟩

end PMix.Zip
