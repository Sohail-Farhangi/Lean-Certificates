module

public import PCoeff.LoomTower

/-! # A large label contributes a visit beyond the closing interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}


theorem sees (hd : ∀ i, P i ∈ piece p.top x (I i))
    (ha : t ≤ position p.top x j) (hv : 0 < vector (List.ofFn I) j) :
    ∃ i, t ≤ P i := by
  by_contra! hn
  have he (i) : I i ≠ j := by
    intro h
    have hi := (hd i).1
    rw [h] at hi
    exact (hn i).not_ge (ha.trans hi)
  rw [vector_eq] at hv
  simp [he] at hv

theorem high {D : Fin k → ℝ} (h : Walk p l q) (hp : p.Valid) (hw : Widths l x D)
    (hn : (itinerary l w).length = n+1) (hc : c ∈ piece q.top D w)
    (ha : t ≤ position p.top x j) (hv : 0 < product ℝ l j w) :
    ∃ i, t ≤ deck (p.iet x) n c i := by
  apply sees (deck_names (read_letter h hp hw hc) hn) ha
  rw [list_names,transported,vector_one,mulVec_single_one]
  exact hv

end Thread

end Hinge

end Prism
end PMix.Fixed
