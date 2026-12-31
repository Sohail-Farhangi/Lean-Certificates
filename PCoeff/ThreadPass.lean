module

public import PCoeff.ThreadLift

/-! # An invariant coloring descends exactly by deleting the common suffix -/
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


theorem pass (he : Step p e q) (hp : p.Valid) :
    Agree p (lift e C) ↔ Agree q C := by
  obtain ⟨hne,A,B,E,hB,hE,hp',hq'⟩ := he
  have hh : (A++[e.winner]).Nodup := by
    rw [hp'] at hp
    cases hs : e.side <;> rw [hs] at hp
    · exact hp.1
    exact hp.2.1
  have hA : e.winner ∉ A := fun h ↦ hh.disjoint h (by simp)
  rw [hp',hq',agree_orient,agree_orient]
  have hw : lift e C e.winner = C e.winner ++ C e.loser := by simp [lift]
  have hl : lift e C e.loser = C e.loser := by simp [lift,hne.symm]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,lift_word hA,
    lift_word hB,lift_word hE,hw,hl,List.append_nil,← List.append_assoc]
  exact ⟨List.append_cancel_right,fun h ↦ congrArg (· ++ C e.loser) h⟩

theorem pull (he : Step p e q) (hs : ∃ A, C e.winner = A ++ C e.loser) :
    ∃ D, C = lift e D := by
  obtain ⟨A,hA⟩ := hs
  refine ⟨Function.update C e.winner A,?_⟩
  funext i
  by_cases hi : i = e.winner
  · subst i; simp [lift,he.1.symm,hA]
  simp [lift,hi]

end Thread

end Hinge

end Prism
end PMix.Fixed
