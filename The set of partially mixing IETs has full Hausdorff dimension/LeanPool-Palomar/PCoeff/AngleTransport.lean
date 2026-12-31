module

public import PCoeff.AngleFunctional

/-! # Transport of height tests through the central and future words -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}


def reduced (S : Shining π) (x : Space (p+2)) := height S.row x ᵥ* S.base.inc

theorem reduce_act (q : Box S) (x : Space (p+2)) :
    reduced S (product ℝ (spell q.word) *ᵥ x) ᵥ* op S q = reduced S x := by
  let M := product ℝ (spell q.word)
  change (height S.row (M *ᵥ x) ᵥ* S.base.inc) ᵥ* S.base.down M = _
  rw [Absolute.Frame.down,← vecMul_vecMul,← vecMul_vecMul,
    S.base.factor (Absolute.Frame.height_basic S.standard.1 _),
    ← height_walk (S.cut.loop q.word) S.standard.1]
  rfl

theorem at_scene (m : ℕ) (x : Space (p+2)) (v : Row S.base.dim) :
    normalMap S (Z.center m) v (scene (Z.gap m) x) = reduced S x ⬝ᵥ v := by
  exact congrArg (· ⬝ᵥ v) (reduce_act (Z.center m) x)

end Bridge

end Mosaic

end PMix.Fixed
