module

public import PCoeff.BreadthPatch

/-! # The area pairing on the compact return coordinates -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}


open Sector

include C hs in
theorem area_range (hx : x ∈ simplex k) (hy : y ∈ source r A) :
    pairing (row r) x y ∈ Set.Icc (Speed.length A)⁻¹ 1 := by
  have hb := source_base C hs hy
  have he := hb.2
  rw [total_eq] at he
  change (∑ i, height r y i*x i) ∈ Set.Icc _ _
  constructor
  · calc
      _ = ∑ i, (Speed.length A)⁻¹*x i := by rw [← Finset.mul_sum,hx.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (source_floor C hs hy i) (hx.1 i)
  refine le_trans ?_ he.le
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (height_nn hb.1 i) (simplex_le hx i)

theorem pair_dual (hr : r.Valid) (h : Walk r l r) (x y : Space k) :
    pairing (row r) (product ℝ l *ᵥ x) y = pairing (row r) x (undo l y) := by
  change height r y ⬝ᵥ _ = height r (undo l y) ⬝ᵥ _
  rw [undo_height h hr,dotProduct_mulVec]

end Return

end PMix.Fixed
