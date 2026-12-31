module

public import PMix.CleanSection

/-! # The roof update under two complete sweeps -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Roof
variable {n : ℕ} (r : Fin (n+1) → ℝ)

theorem mul_block (j : Fin (n+1)) (S : Finset (Fin (n+1))) (i : Fin (n+1)) :
    (r ᵥ* (1 + block ℝ j S)) i = r i + if i ∈ S then r j else 0 := by
  rw [vecMul_add,vecMul_one,Pi.add_apply,vecMul,dotProduct]
  by_cases h : i ∈ S <;> simp [block,h]

theorem bottom (m : ℕ) (i : Fin (n+1)) :
    (r ᵥ* product ℝ (copies (bottomWord n) m)) i =
      r i + if 0 < i then (m:ℝ) * r 0 else 0 := by
  induction m generalizing i with
  | zero => simp [copies,product]
  | succ m ih =>
    rw [copies,product_append,← vecMul_vecMul]
    have h : product ℝ (bottomWord n) = 1 + block ℝ 0 (Ioi 0) := by
      rw [bottomWord,product_arrows]
      exact bottomSweep_eq ℝ 0
    rw [h,mul_block,ih,ih]
    simp only [mem_Ioi,lt_self_iff_false,ite_false,add_zero,Nat.cast_succ]
    split <;> ring

def tours (n m : ℕ) := copies (bottomWord n) m ++ topWord n

theorem walk (hn : 0 < n) (m : ℕ) : Walk (reversal n) (tours n m) (reversal n) :=
  ((walk_bottom hn).copies m).append (walk_topLoop n)

theorem update (hn : 0 < n) (m : ℕ) (i : Fin (n+1)) :
    (r ᵥ* product ℝ (tours n m)) i =
      r i + (if 0 < i then m * r 0 else 0) +
            (if i < Fin.last n then r (Fin.last n) + m * r 0 else 0) := by
  rw [tours,product_append,← vecMul_vecMul,product_topWord,topLoop,topStart_eq,
      mul_block,bottom,bottom]
  simp only [mem_Iio,ite_eq_left (show (0 : Fin (n+1)) < Fin.last n from hn)]

end Roof
end PMix.Reversal
