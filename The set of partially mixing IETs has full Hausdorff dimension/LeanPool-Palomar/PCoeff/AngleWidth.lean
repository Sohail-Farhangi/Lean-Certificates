module

public import PCoeff.AngleTransport

/-! # Uniform width bound after an arbitrary return word -/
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


variable {H : Block S.row S.L S.R j}

theorem den_one (H : Block S.row S.L S.R j) (hx : x ∈ slice S.R) :
    1 ≤ den H x := by
  rw [den,mass_as_column_sum,← hx.2.2]
  apply Finset.sum_le_sum
  intro i _
  exact le_mul_of_one_le_left (hx.2.1 i)
    (((entry_grow _ i i).2 rfl).trans (Finset.single_le_sum
      (f:=fun u ↦ product ℝ (spell H) u i) (fun u _ ↦ (entry_grow _ u i).1)
      (Finset.mem_univ i)))

theorem reduced_width (H : Block S.row S.L S.R j) (x : Space (p+2)) :
    reduced S (widthMap H x) ᵥ* S.base.down (product ℝ (spell H)) =
      (den H x)⁻¹ • reduced S x := by
  rw [reduced,Absolute.Frame.down,← vecMul_vecMul,← vecMul_vecMul,
    S.base.factor (Absolute.Frame.height_basic S.standard.1 _),
    ← undo_height (S.cut.loop H) S.standard.1,inv_width S.cut]
  change Suspend.row S.row (_ • x) ᵥ* S.base.inc = _
  rw [map_smul,smul_vecMul]
  rfl

end Bridge

end Mosaic

end PMix.Fixed
