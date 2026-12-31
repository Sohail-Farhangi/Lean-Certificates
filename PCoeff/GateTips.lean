module

public import PCoeff.GateCost
public import PCoeff.GatePaths

/-! # Summing endpoint counts over the sparse patterns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


def tips (B c : ℝ) (m n : ℕ) :=
  (patterns c m).biUnion (branches F B c m n)

theorem tip_cost (k : ℕ) (hb : 0 < B) {q : ℝ} (hq : 0 < q) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (F : ℕ → Square k) (m n : ℕ),
      ((tips F B c m n).card:ℝ) * exp (-q*m) ≤ K * exp (-(q/2)*m) := by
  have hu := fan_ge k hb
  have hv := zero_lt_one.trans_le hu
  obtain ⟨c,hc,_,hh⟩ := rare_patterns hq
    (add_nonneg (Nat.cast_nonneg k) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_nonneg hu)))
  refine ⟨c,5^k*fan k B,hc,by positivity,fun F m n ↦ ?_⟩
  unfold tips
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (exp_pos _).le).trans
  rw [Nat.cast_sum,sum_mul]
  apply hh _ _ _ (by positivity)
  intro J hJ
  apply (mul_le_mul_of_nonneg_right (cost F J hb hc hJ n) (exp_pos _).le).trans_eq
  rw [mul_assoc _ (exp _) _,← exp_add]
  congr 2
  ring

end PMix.Window.Gate
