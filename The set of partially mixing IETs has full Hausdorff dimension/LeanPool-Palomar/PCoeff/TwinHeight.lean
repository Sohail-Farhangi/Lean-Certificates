module

public import PCoeff.TimeBoost
public import PCoeff.ChartCase

/-! # Uniform bounds for the height of a tower in the middle of a gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


include C hs
theorem after_floor (h : Walk r l p) (hx : x ∈ source r A) :
    (Speed.length A)⁻¹ * Speed.length l ≤ total p (undo l x) := by
  rw [total_eq,undo_height h hs.1,Speed.length_eq l,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [vecMul,dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (source_floor C hs hx i)
    (h.positiveColumns.nonneg i j)

theorem after_high (h : Walk r l p) (hx : x ∈ source r A) (i : Fin k) :
    height p (undo l x) i ≤ tick l i := by
  have hh := source_base C hs hx
  rw [undo_height h hs.1,tick]
  simp only [vecMul,dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    ((height_le hh.1 j).trans_eq hh.2) (h.positiveColumns.nonneg j i)

theorem after_tower (h : Walk r l p) (hx : x ∈ source r A) (i : Fin k)
    (hy : y ∈ slice J) (hw : Widths l y z) :
    height p (undo l x) i * z i ≤ 1 := by
  have hh := undo_cone h hs.1 (source_base C hs hx).1
  have hp := (h.width_iff.mp hw).1
  have ha := transport_area h hs.1 z x
  rw [← (h.width_iff.mp hw).2] at ha
  refine le_trans ?_ (ha ▸ (area_normal C hs hy hx).2 :
    height p (undo l x) ⬝ᵥ z ≤ 1)
  exact Finset.single_le_sum (f:=fun j ↦ height p (undo l x) j * z j)
    (fun j _ ↦ mul_nonneg (height_nn hh j) (hp j).le) (Finset.mem_univ i)

end Return
end PMix.Fixed
