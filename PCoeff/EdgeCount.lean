module

public import PCoeff.ScoreTime

/-! # Transport of integer visits along an arbitrary word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem append_vector (u w : List (Fin k)) : vector (u++w) = vector u + vector w := by
  funext j; simp [vector,visits_append]

theorem cons_vector (i : Fin k) (u : List (Fin k)) :
    vector (i::u) = vector [i] + vector u := append_vector [i] u

theorem transported (l : List (Arrow (Fin k))) (i : Fin k) :
    vector (itinerary l i) = product ℝ l *ᵥ vector [i] := by
  funext j
  rw [vector,itinerary_visits,cast_product]
  simp [vector,mulVec,dotProduct,Rauzy.visits]

def unfoldPath (l : List (Arrow (Fin k))) (u : List (Fin k)) :=
  u.flatMap (itinerary l)

theorem unfold_vector (l : List (Arrow (Fin k))) (u : List (Fin k)) :
    vector (unfoldPath l u) = product ℝ l *ᵥ vector u := by
  induction u with
  | nil =>
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,visits]
    simp [unfoldPath,he]
  | cons i u ih =>
    change vector (itinerary l i ++ unfoldPath l u) = _
    rw [append_vector,transported,ih,cons_vector i u,mulVec_add]

end Edge

end PMix.Fixed
