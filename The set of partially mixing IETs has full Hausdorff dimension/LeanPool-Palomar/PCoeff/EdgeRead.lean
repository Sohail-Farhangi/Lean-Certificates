module

public import PCoeff.ScoreTime

/-! # Arithmetic of successive labelled paths -/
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

theorem follow_add (h : follows p x u a b) (g : follows p x w b t) :
    follows p x (u++w) a t := by
  induction u generalizing a with
  | nil => rw [follows] at h; exact h.symm ▸ g
  | cons i u ih =>
    rw [follows] at h
    rw [List.cons_append,follows]
    exact ⟨h.1,ih h.2⟩

theorem ending (h : follows p x u a b) : (p.iet x)^[u.length] a = b := by
  induction u generalizing a with
  | nil => exact h
  | cons i u ih =>
    rw [follows] at h
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih h.2

theorem followed (h : (p.iet x)^[u.length] a = b)
    (g : ∀ j (hj : j < u.length), (p.iet x)^[j] a ∈ piece p.top x u[j]) :
    follows p x u a b := by
  induction u generalizing a with
  | nil => exact h
  | cons i u ih =>
    rw [List.length_cons,Function.iterate_succ_apply] at h
    rw [follows]
    refine ⟨g 0 (by simp),ih h ?_⟩
    intro j hj
    have hg := g j.succ (Nat.succ_lt_succ hj)
    rw [Function.iterate_succ_apply] at hg
    exact hg

theorem read_letter (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (ha : a ∈ piece q.top y i) : follows p x (itinerary l i) a (q.iet y a) := by
  have ht := h.tower hp hx ha
  exact followed ht.1.2.2.1 ht.2

end Edge

end PMix.Fixed
