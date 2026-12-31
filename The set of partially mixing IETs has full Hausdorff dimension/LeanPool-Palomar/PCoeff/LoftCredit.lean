module

public import PCoeff.LoftFloor

/-! # Uniform control of the correction to an empirical rank -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


variable {w : Fin k}

def credit (p : Rows (Fin k)) (x : Fin k → ℝ) (a d : ℝ) (n : ℕ) (w : Fin k) :=
  (pay (p.iet x) a d a n + rank (p.iet x) n a (position p.top x w))/2

theorem credit_bdd (hz : ∀ i, 0 < z i) (hd : 0 ≤ d) (ha : Run p x f n d a) (w : Fin k) :
    credit p x a d n w ∈ Icc 0 ((∑ i, (z i)⁻¹) * (z ⬝ᵥ f)) := by
  have hv : pay (p.iet x) a d a n ≤ (n:ℝ) := by
    have ht : (n:ℝ) = ∑ _i ∈ Finset.range n, (1:ℝ) := by simp
    rw [ht,pay]
    apply Finset.sum_le_sum
    intro i _
    unfold band probe
    split_ifs <;> norm_num
  have hu : (n:ℝ) ≤ (∑ i, (z i)⁻¹) * (z ⬝ᵥ f) := by
    obtain ⟨U,_,rfl,rfl⟩ := ha
    exact Relay.toll hz U
  have he := capped hz ha (position p.top x w)
  unfold credit
  constructor
  · exact div_nonneg (add_nonneg (pay_nn _ hd _ _ _) he.1) (by norm_num)
  linarith only [hv,hu,he.2]

end Loft
end Relay
end RankBand
end PMix.Fixed
