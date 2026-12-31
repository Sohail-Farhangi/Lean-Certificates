module

public import PCoeff.RelayTime
public import PCoeff.RelayPay

/-! # A common bound on the possible ranks from a positive roof -/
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

theorem toll (hz : ∀ i, 0 < z i) (U : List (Fin k)) :
    (U.length:ℝ) ≤ (∑ i, (z i)⁻¹) * Edge.cost z U := by
  induction U with
  | nil => simp [Edge.cost,dotProduct,vector,visits]
  | cons i U ih =>
    have hh := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i ↦ (z i)⁻¹) (fun i _ ↦ (inv_pos.mpr (hz i)).le) (Finset.mem_univ i)
    have hh' := mul_le_mul_of_nonneg_right hh (hz i).le
    rw [inv_mul_cancel₀ (hz i).ne'] at hh'
    rw [List.length_cons,Nat.cast_succ,show i::U = [i]++U from rfl,Edge.cost_add,
      Edge.cost_one,mul_add,add_comm _ (1:ℝ)]
    exact add_le_add hh' ih

theorem capped (hz : ∀ i, 0 < z i) (ha : Run p x f n d a) (y : ℝ) :
    rank (p.iet x) n a y ∈ Icc 0 ((∑ i, (z i)⁻¹) * (z ⬝ᵥ f)) := by
  obtain ⟨U,_,rfl,rfl⟩ := ha
  constructor
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    unfold probe
    split <;> norm_num
  refine le_trans ?_ (toll hz U)
  have h : (U.length:ℝ) = ∑ _i ∈ Finset.range U.length, (1:ℝ) := by simp
  rw [h]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold probe
  split <;> norm_num

end Relay
end RankBand
end PMix.Fixed
