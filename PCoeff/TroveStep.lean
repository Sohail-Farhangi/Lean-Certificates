module

public import PCoeff.BankBalance
public import PCoeff.BankLarge

/-! # A wide winner followed only by small losers has one uninterrupted run -/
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


theorem step (he : Step p e q) (hp : p.Valid) (hx : WidthStep e x y)
    (hw : D < y e.winner) (ha : |p.jump x e.winner| = tails D p x) :
    |q.jump y e.winner| = tails D q y := by
  obtain ⟨U,hu,h₁,h₂⟩ := faces he
  have hy := (he.width_iff.mp hx).1
  have hw' : D < x e.winner := hw.trans_le (by rw [hx.2.2.1]; exact sub_le_self _ (hx.1 _).le)
  rw [h₁.distance hp hx.1,h₁.tails_eq hw'] at ha
  rw [h₂.distance (he.valid hp) hy,h₂.tails_eq hw]
  apply (tail_below hy _ _).2.mpr
  obtain ⟨hU,hl⟩ := thin_last.mp ((tail_below hx.1 _ _).2.mp ha)
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · rwa [hx.2.2.2 _ he.1.symm]
  rw [hx.2.2.2 _ (fun hh ↦ hu (hh ▸ hj))]
  exact hU _ hj

end Trove
end Bank
end Traverse
end PMix.Fixed
