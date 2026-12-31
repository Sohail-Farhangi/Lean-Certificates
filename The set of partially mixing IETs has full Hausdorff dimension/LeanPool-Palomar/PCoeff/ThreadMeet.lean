module

public import PCoeff.ThreadSolid
public import PCoeff.ThreadTail

/-! # Exposing a nonempty terminal block without changing the data -/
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


theorem Pair.silent (hc : Pair p C) (he : Step p e q) (hp : p.Valid)
    (h : C e.loser = []) : Pair q C := by
  have hh : lift e C = C := by
    funext i; simp [lift,h]
  exact Pair.back (by rw [hh]; exact hc) he hp

theorem Pair.opening (hc : Pair p C) (hp : p.Valid) (h : Walk p l q)
    (hn : Ink.Meets q (size C)) :
    ∃ r, Reach p r ∧ Pair r C ∧ Ink.Meets r (size C) := by
  induction h with
  | nil => exact ⟨_,reach_self _,hc,hn⟩
  | @cons p q r e l he h ih =>
    by_cases hm : Ink.Meets p (size C)
    · exact ⟨_,reach_self _,hc,hm⟩
    have hz : C e.loser = [] := by
      rw [← size_zero]
      by_contra hg
      apply hm
      obtain ⟨s,m,n⟩ := e
      obtain ⟨_,A,B,E,_,_,rfl,_⟩ := he
      refine ⟨n,B++m::E,hg,?_⟩
      cases s <;> simp [orient]
    obtain ⟨r,hr,h₁,h₂⟩ := ih (hc.silent he hp hz) (he.valid hp) hn
    exact ⟨r,chain ((reach_self _).step he) hr,h₁,h₂⟩

theorem Pair.active (hc : Pair p C) : ∃ i, size C i ≠ 0 := by
  by_contra! hn
  apply hc.apart
  funext i
  have he := (size_zero _).mp (hn i)
  simp [count,he]

end Thread

end Hinge

end Prism
end PMix.Fixed
