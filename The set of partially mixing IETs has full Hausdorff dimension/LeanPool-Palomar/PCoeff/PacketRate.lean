module

public import PCoeff.PacketBound

/-! # A common entropy bound for both packet lengths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}


namespace Pack

def entropy (G : Gauge α) (C : ℝ) := G.crude + G.a*C + 1

theorem entropy_pos (G : Gauge α) (hC : 0 < C) : 0 < entropy G C := by
  have h₁ := G.crude_nn
  have h₂ := G.apos
  unfold entropy
  positivity

theorem alphabet_bound (D : Pack G C ρ n ι η) (hC : 0 < C) :
    (Fintype.card (ι ⊕ η) : ℝ) ≤ exp (entropy G C*n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast D.H.pos
  have hc := add_nonneg G.crude_nn (mul_nonneg G.apos hC.le)
  have h₁ := (D.F.bound D.left).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by simpa using hn : ((1:ℕ):ℝ) ≤ n) hc))
  rw [Fintype.card_sum,Nat.cast_add,entropy,add_mul,one_mul,exp_add]
  have hh : 2 ≤ exp (n:ℝ) := by linarith only [hn,add_one_le_exp (n:ℝ)]
  refine (add_le_add h₁ (D.H.bound D.right)).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le
end Pack

end Deck

end PMix.Fixed
