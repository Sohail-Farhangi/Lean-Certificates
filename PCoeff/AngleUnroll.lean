module

public import PCoeff.AngleTransport

/-! # Absolute action of a whole future prefix -/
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


open PMix.Window PMix.Tree
variable (H : ℤ → Box S) (l : ℤ)

theorem product_patch (j : ℕ) :
    prod H l j = multiply S.base.mat (Radial.Plant.patch H l j) := by
  induction j with
  | zero => simp [Wings.prod,clip,word,multiply,patch_zero]
  | succ j ih =>
    rw [prod_add,ih,patch_add,patch_one,multiply_append]
    have he := S.base.bundle_eq S.cut S.standard.1 id (H (l+j))
    simp [Wings.prod,clip,word,multiply] at he ⊢
    exact congrArg (_ * ·) he

theorem product_part (j : ℕ) :
    prod H l j = S.base.down (product ℝ (spell
      (part (unroll H) (seam H l) (Radial.Plant.patch H l j).length))) := by
  rw [product_patch,← unroll_patch H l j,S.base.reduced S.cut S.standard.1,List.length_ofFn]
  rfl

end Bridge

end Mosaic

end PMix.Fixed
