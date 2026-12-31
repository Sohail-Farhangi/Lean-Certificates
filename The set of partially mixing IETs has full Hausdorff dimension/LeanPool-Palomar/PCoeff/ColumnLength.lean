module

public import PCoeff.HeightDecay
public import PMix.GapCover

/-! # Column heights along an arbitrary Rauzy path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


def length (l : List (Arrow (Fin k))) := ∑ i, final l 1 i

theorem final_tall (hx : Tall x) (l : List (Arrow (Fin k))) :
    Tall (final l x) := by
  induction l generalizing x with
  | nil => rwa [final_nil]
  | cons e l ih =>
    rw [final_cons]
    exact ih (hx.after_gain _ _)

theorem final_mono (hx : Tall x) (l : List (Arrow (Fin k))) : x ≤ final l x := by
  induction l generalizing x with
  | nil => rw [final_nil]
  | cons e l ih =>
    rw [final_cons]
    exact le_trans (hx.le_gain _ _) (ih (hx.after_gain _ _))

theorem final_prefix (l v : List (Arrow (Fin k))) :
    final l 1 ≤ final (l ++ v) 1 := by
  rw [final_append]
  exact final_mono (final_tall (tall_one _) _) _

theorem component (l : List (Arrow (Fin k))) (i : Fin k) :
    final l 1 i ≤ length l :=
  Finset.single_le_sum (fun j _ ↦ ((final_tall (tall_one k) l).pos j).le) (mem_univ i)

theorem length_ge (l : List (Arrow (Fin k))) : (k:ℝ) ≤ length l := by
  simpa only [length,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ final_tall (tall_one k) l i)

theorem length_pos [NeZero k] (l : List (Arrow (Fin k))) : 0 < length l :=
  lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)) (length_ge l)

theorem length_eq (l : List (Arrow (Fin k))) :
    length l = ∑ j, ∑ i, product ℝ l i j := by
  simp [length,final,vecMul,dotProduct]

end Speed

end PMix.Fixed
