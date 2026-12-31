module

public import PCoeff.TroveGuard

/-! # The first excessive height occurs at a wide loser -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem at_step (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hs : Safe D T x (height p z)) (hn : ¬ Safe D T y (height q (undo [e] z))) :
    D < x e.loser ∧ T < height p z e.loser + height p z e.winner := by
  have hl : Walk p [e] q := .cons he (.nil q)
  have hx : y e.loser = x e.loser := hw.2.2.2 _ he.1.symm
  have hy : Widths [e] x y := ⟨y,hw,(he.width_iff.mp hw).1,rfl⟩
  have ht : height q (undo [e] z) = height p z ᵥ* e.matrix ℝ := by
    rw [undo_height hl hp]
    simp [product]
  rw [ht] at hn
  by_contra hh
  refine hn ⟨fun i ↦ (hs.1 i).trans_le ?_,?_⟩
  · rw [Pairs.apply_row,Pairs.move]
    split
    · exact le_add_of_nonneg_right (hs.1 _).le
    exact le_rfl
  intro i hi
  rw [Pairs.apply_row,Pairs.move]
  by_cases hl : i = e.loser
  · rw [hl,hx] at hi
    rw [ite_eq_left hl,hl]
    exact le_of_not_gt (fun h ↦ hh ⟨hi,h⟩)
  rw [ite_eq_right hl]
  exact hs.2 i (hi.trans_le (width_mono hy i))

end Trove
end Bank
end Traverse
end PMix.Fixed
