module

public import PCoeff.StrandStart
public import PCoeff.BankPrimitive

/-! # Bounding the primitive product by the displacement relative to the width -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed






variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


theorem power_small (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (h : Walk C.row M q) (hw : Widths M (widthMap H x) y)
    (hm : multiple q (undo M f) i) (ha : 0 < a)
    (hl : |C.row.jump (widthMap H x) ⬝ᵥ f| < a * y i) :
    |C.row.jump (widthMap H x) ⬝ᵥ pole M i| * (height C.row z ⬝ᵥ pole M i) < a := by
  obtain ⟨m,hm',hd,_⟩ := period h C.standard.1 hw hm z
  rw [hd,abs_mul,abs_of_pos (Nat.cast_pos.mpr hm')] at hl
  have hh := (le_mul_of_one_le_left (abs_nonneg (q.jump y i))
    (by exact_mod_cast (show 1 ≤ m from hm') : (1:ℝ) ≤ m)).trans_lt hl
  have hc := (source_base C.cut C.standard hz).1
  have ht (j) : 0 < height q (undo M z) j := (fee_pos C.cut).trans_le
    ((source_floor C.cut C.standard hz j).trans (height_mono h C.standard.1 hc j))
  have he := (area_normal C.cut C.standard (width_apply C.cut H hx).1 hz).2
  rw [(h.width_iff.mp hw).2,transport_area h C.standard.1] at he
  have hi := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _ ↦ mul_nonneg (ht j).le ((h.width_iff.mp hw).1 j).le) (Finset.mem_univ i)).trans he
  rw [pole_jump h C.standard.1 hw,vertical h C.standard.1]
  refine (mul_lt_mul_of_pos_right hh (ht i)).trans_le ?_
  rw [mul_assoc,mul_comm (y i)]
  exact mul_le_of_le_one_right ha.le hi

end Spot
end Peak.Channeled
end PMix.Fixed
