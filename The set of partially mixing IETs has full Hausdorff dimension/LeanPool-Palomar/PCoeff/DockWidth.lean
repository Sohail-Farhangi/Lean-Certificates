module

public import PCoeff.DockLong
public import PCoeff.ShellReturn
public import PCoeff.SplitTest

/-! # Normalized directions of strictly positive widths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}


theorem width_dir (C : Return.Cut r A J) (hx : x ∈ raw J) :
    dir (breadth k) x ∈ slice J ∧ 0 < breadth k x := by
  let _ := C.ne
  have hp := C.right.raw_pos hx
  have ht : 0 < breadth k x := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  exact ⟨⟨raw_smul hx (inv_pos.mpr ht),normalized_to_simplex (pos_normalized hp)⟩,
    ht⟩

theorem raw_dir (hx : 0 < breadth k x) :
    dir (breadth k) x ∈ raw l ↔ x ∈ raw l := by
  constructor
  · intro ha
    simpa only [dir_restore _ hx.ne'] using raw_smul ha hx
  exact fun ha ↦ raw_smul ha (inv_pos.mpr hx)

theorem positive_area (C : Return.Cut r A J) (hs : Standard r)
    (hx : dir (breadth k) x ∈ slice J) (hz : unitVec r z ∈ inlet r A)
    (hx' : 0 < breadth k x) (hz' : 0 < total r z) :
    0 < pairing (row r) x z := by
  have he : 0 < height r (unitVec r z) ⬝ᵥ dir (breadth k) x :=
    (fee_pos C).trans_le (area_normal C hs hx (inlet_source hz)).1
  change 0 < row r ((total r z)⁻¹ • z) ⬝ᵥ ((breadth k x)⁻¹ • x) at he
  rw [map_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
  exact pos_of_mul_pos_right (pos_of_mul_pos_right he (inv_pos.mpr hx').le) (inv_pos.mpr hz').le

end Dock
end PMix.Fixed
