module

public import PCoeff.FlagStep
public import PCoeff.FlagNorm

/-! # The inverse matrix on the suspension cone -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def undo (l : List (Arrow (Fin k))) := Matrix.toLin' (product ℝ l)⁻¹

theorem cancel (h : Walk p l q) (x : Fin k → ℝ) :
    product ℝ l *ᵥ undo l x = x := by
  rw [undo,Matrix.toLin'_apply,mulVec_mulVec,mul_nonsing_inv _
    (by rw [h.det_product]; exact isUnit_one),one_mulVec]

theorem cancel' (h : Walk p l q) (x : Fin k → ℝ) :
    undo l (product ℝ l *ᵥ x) = x := by
  rw [undo,Matrix.toLin'_apply,mulVec_mulVec,nonsing_inv_mul _
    (by rw [h.det_product]; exact isUnit_one),one_mulVec]

theorem undo_append (h : Walk p l q) (g : Walk q v r) (x : Fin k → ℝ) :
    undo (l++v) x = undo v (undo l x) := by
  have he := cancel (h.append g) x
  rw [product_append,← mulVec_mulVec] at he
  have hh := congrArg (undo l) he
  rw [cancel' h] at hh
  rw [← hh,cancel' g]

theorem undo_cone (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p) :
    undo l x ∈ cone q :=
  cone_walk h hp (by rw [cancel h]; exact hx)

theorem undo_height (h : Walk p l q) (hp : p.Valid) (x : Fin k → ℝ) :
    height q (undo l x) = height p x ᵥ* product ℝ l := by
  rw [height_walk h hp,cancel h]

theorem undo_inside (h : Walk p l q) (hp : p.Valid) (hx : x ∈ interior (cone p)) :
    undo l x ∈ interior (cone q) := by
  have ht : IsOpen ((Matrix.toLin' (product ℝ l)) ⁻¹' interior (cone p)) :=
    (isOpen_interior (s:=cone p)).preimage (Matrix.toLin' (product ℝ l)).continuous_of_finiteDimensional
  refine interior_maximal (fun y hy ↦ cone_walk h hp (interior_subset hy)) ht ?_
  rw [Set.mem_preimage,Matrix.toLin'_apply,cancel h]
  exact hx

end Suspend

end PMix.Fixed
