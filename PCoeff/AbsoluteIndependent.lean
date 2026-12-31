module

public import PCoeff.AbsoluteForm
public import PCoeff.AbsoluteBasic
public import PCoeff.EdgeSeparate
public import PMix.Regular

/-! # Independence on absolute homology implies separation of return times -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge


theorem vector_grid (u : List (Fin k)) : Grid (Clock.vector u) := by
  refine ⟨fun i ↦ (Rauzy.visits u i : ℤ),?_⟩
  funext i
  simp [Clock.vector,integerRow]

theorem height_basic (hp : p.Valid) (z : Row k) :
    Basic p (Suspend.height p z) := by
  intro x hx
  rw [← applied,← dotProduct_mulVec,column_form hp,hx,neg_zero,dotProduct_zero]

theorem independent (hp : p.Valid) (hx : Basic p x)
    (hi : Window.Independent (x ᵥ* B.inc)) : Edge.Separated p x := by
  intro u w he
  let y := Clock.vector u - Clock.vector w
  have hy := B.grid_cut hp ((vector_grid u).sub (vector_grid w))
  have ht : x ⬝ᵥ y = 0 := by unfold y; rw [dotProduct_sub]; exact sub_eq_zero.mpr he
  apply B.cut_zero.mp
  by_contra hh
  apply hi _ hy hh
  rw [Matrix.dotProduct_mulVec,B.factor hx]
  exact ht

end Frame

end Absolute

end PMix.Fixed
