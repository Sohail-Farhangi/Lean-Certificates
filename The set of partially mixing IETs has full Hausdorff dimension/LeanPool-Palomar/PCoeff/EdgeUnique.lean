module

public import PCoeff.EdgeCost
public import PCoeff.EdgeCycle

/-! # Equal positive roof times give uniqueness in both directions -/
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

variable {s : ℝ} {L : List (Fin k)}


theorem end_le (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (h : follows p x u a b) (h' : follows p x w a t) (he : cost z u = cost z w)
    (hl : u.length ≤ w.length) : b = t := by
  obtain ⟨W,rfl,hW⟩ := follow_prefix hp hx h h' hl
  rw [cost_add,eq_comm,add_eq_left] at he
  rw [cost_zero hz he,follows] at hW
  exact hW

theorem end_unique (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (h : follows p x u a b) (h' : follows p x w a t) (he : cost z u = cost z w) :
    b = t := by
  rcases le_total u.length w.length with hl|hl
  · exact end_le hp hx hz h h' he hl
  exact (end_le hp hx hz h' h he.symm hl).symm

theorem start_unique (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (h : follows p x u a t) (h' : follows p x w b t) (he : cost z u = cost z w) :
    a = b := by
  induction u using List.reverseRecOn generalizing w t with
  | nil =>
    have hh := cost_zero hz (u:=w) (by rw [← he]; simp [cost,vector,dotProduct,visits])
    subst w
    rw [follows] at h h'
    exact h.trans h'.symm
  | append_singleton u i ih =>
    induction w using List.reverseRecOn with
    | nil =>
      have hh := cost_zero hz (u:=u++[i]) (by rw [he]; simp [cost,vector,dotProduct,visits])
      simp at hh
    | append_singleton w j _ =>
      obtain ⟨c,hc,hi,hct⟩ := take_last h
      obtain ⟨d,hd,hj,hdt⟩ := take_last h'
      obtain ⟨rfl,rfl⟩ := unique_pre hp hx hi hj (hct.trans hdt.symm)
      rw [cost_add,cost_add,add_left_inj] at he
      exact ih hc hd he

end Edge

end PMix.Fixed
