module

public import PCoeff.GateScreen

/-! # Picking the free-suffix length before choosing a small density -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {L : ℕ} {σ : ℝ}

theorem duration (hb : 2 ≤ B) (hs : 0 < σ) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, (B^(m/L))^2 ≤ exp ((σ/4)*m) := by
  have hv : 0 < B := by linarith
  have hw := log_pos (show 1 < B by linarith)
  obtain ⟨L,hl⟩ := exists_nat_gt (2 * log B / (σ/4))
  have ht : 0 < (L:ℝ) := lt_trans (by positivity) hl
  refine ⟨L,by exact_mod_cast ht,fun m ↦ ?_⟩
  conv_lhs => rw [← exp_log hv,← exp_nat_mul,← exp_nat_mul]
  rw [exp_le_exp]
  have hd : (L:ℝ)*((m/L:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m L
  push_cast
  have hz := (div_lt_iff₀ (by positivity : 0 < σ/4)).mp hl
  linarith only [mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg (α:=ℝ) (m/L)),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ σ/4)]

end PMix.Window.Gate
