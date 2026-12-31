module

public import PCoeff.MosaicDiscrepancy

/-! # Pruning long letters and estimating the small count -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


def prune (w : Fin k) (u : List (Fin k)) := u.filter (· != w)

theorem prune_length (w : Fin k) (u : List (Fin k)) : (prune w u).length = visits w u := by
  unfold prune
  induction u with
  | nil => rfl
  | cons i u ih => by_cases he : i = w <;> simp_all [visits]

theorem prune_cost (hw : z w = 0) (u : List (Fin k)) : cost z (prune w u) = cost z u := by
  unfold prune
  induction u with
  | nil => rfl
  | cons i u ih =>
    have he (v : List (Fin k)) : cost z (i::v) = z i + cost z v := by
      rw [show i::v = [i]++v from rfl,cost_add,cost_one]
    rw [he]
    by_cases hi : i = w <;> simp [he,ih,hi,hw]

theorem visits_lower (h : Rail p w) (hx : ∀ i, 0 < x i) (u : List (Fin k)) :
    visits w u * x w ≤ cost (p.jump x) u + u.length * period p w x := by
  induction u with
  | nil => simp [cost,vector,PMix.Rauzy.visits,visits,dotProduct]
  | cons i u ih =>
    rw [visits,List.length_cons,show i::u = [i]++u from rfl,cost_add,cost_one]
    by_cases hi : i = w
    · rw [ite_eq_left hi,hi,h.jump,Nat.cast_succ]
      linarith only [ih]
    rw [ite_eq_right hi,Nat.cast_succ,Nat.cast_succ,Rows.jump]
    unfold period at *
    linarith only [ih,h.top_le hx i,h.bottom_le hx hi]

end Mosaic

end PMix.Fixed
