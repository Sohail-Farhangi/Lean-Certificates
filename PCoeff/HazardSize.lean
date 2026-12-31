module

public import PCoeff.HazardCharge
public import PCoeff.LengthBounds

/-! # Control by the size of the path matrix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Real

theorem charge_bound [NeZero k] (hx : Tall x) (hs : ∀ i, x i ≤ R) (h : Walk p l q) :
    charge x l ≤ k * (log R + log (Speed.length l)) := by
  have hr : 0 < R := (hx.pos 0).trans_le (hs 0)
  have hm (j) : final l x j ≤ R * Speed.length l := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (component l j) hr.le)
    rw [show final l 1 j = ∑ i, product ℝ l i j by simp [final,vecMul,dotProduct],
      Finset.mul_sum]
    simp only [final,vecMul,dotProduct]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs i)
      (h.positiveColumns.nonneg i j)
  have he : 1 ≤ ∏ j, x j := by
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ ↦ (1:ℝ)) (g:=x)
      (fun _ _ ↦ zero_le_one) (fun j _ ↦ hx j)
  have ht : ∏ j, final l x j ≤ (R * Speed.length l)^k := by
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=final l x)
      (g:=fun _ ↦ R*Speed.length l) (fun i _ ↦ ((final_tall hx l).pos i).le) (fun j _ ↦ hm j)
  rw [charge,← log_mul hr.ne' (length_pos l).ne',← log_pow]
  exact (sub_le_self _ (log_nonneg he)).trans (log_le_log (final_tall hx l).prod_pos ht)

theorem length_count (l : List (Arrow (Fin k))) : (l.length:ℝ) ≤ Speed.length l := by
  suffices hs : ∀ x : Fin k → ℝ, Tall x → (l.length:ℝ) + ∑ m, x m ≤ ∑ m, final l x m by
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ zero_le_one)) (hs 1 (tall_one _))
  induction l with
  | nil => simp [final_nil]
  | cons e l ih =>
    intro x hx
    have hh := ih _ (hx.after_gain e.winner e.loser)
    simp only [gain,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hh
    rw [final_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hh,hx e.winner]

end Hazard
end Prism
end PMix.Fixed
