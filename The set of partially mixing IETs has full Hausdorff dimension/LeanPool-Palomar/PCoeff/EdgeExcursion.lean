module

public import PCoeff.EdgePeel
public import PCoeff.EdgeCount

/-! # Paths in a first-return base are complete concatenations -/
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


theorem lift (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (hw : follows q y w a b) : follows p x (unfoldPath l w) a b := by
  induction w generalizing a with
  | nil => exact hw
  | cons i w ih =>
    rw [follows] at hw
    exact follow_add (read_letter h hp hx hw.1) (ih hw.2)

theorem descend {w : List (Fin k)} {a : ℝ} (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (ha : a ∈ base y) (hb : b ∈ base y) (hf : follows p x w a b) :
    ∃ u, w = unfoldPath l u ∧ follows q y u a b := by
  by_cases hw : w = []
  · subst w; exact ⟨[],rfl,hf⟩
  obtain ⟨i,W,hi,he,hW⟩ := peel h hp hx ha hb hf hw
  have hs : W.length < w.length := by
    rw [he,List.length_append]
    exact Nat.lt_add_of_pos_left (itinerary_pos _ _)
  have hm := (h.valid hp).iet_mem (h.width_iff.mp hx).1 hi
  obtain ⟨u,rfl,hu⟩ := descend h hp hx hm hb hW
  refine ⟨i::u,he,?_⟩
  rw [follows]
  exact ⟨hi,hu⟩
termination_by w.length

end Edge

end PMix.Fixed
