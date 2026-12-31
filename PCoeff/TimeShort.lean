module

public import PCoeff.TimeBoost

/-! # A single small normalized duration implies the uniform short-word test -/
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



variable {x' y' : Space k} {e E D : ℝ}

variable {V : Block r A J n} {R : ℝ}


variable {U : List (Fin k)}

theorem cost_cap (hz : ∀ i, z i ≤ 1) (U : List (Fin k)) :
    Edge.cost z U ≤ U.length := by
  induction U with
  | nil => simp [Edge.cost,vector,dotProduct,Rauzy.visits]
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,show i::l = [i]++l from rfl,
      Edge.cost_add,cost_one,add_comm]
    exact add_le_add ih (hz i)

include C hs in
theorem cost_short (hy : y ∈ source r A)
    (he : Edge.cost (height r y) U < ((Speed.length A)⁻¹)^3 * boost H y) :
    Short H (vector U) := by
  intro z hz i
  have h := source_base C hs hz
  have hc := cost_cap (fun j ↦ (height_le h.1 j).trans_eq h.2) U
  have ht := cost_floor (source_floor C hs hy) U
  have hp := fee_pos C
  refine hc.trans_lt ((lt_of_lt_of_le ?_ (boost_min C hs hz H i)))
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (boost_cmp C hs hy hz H) hp.le)
  apply lt_of_mul_lt_mul_left _ hp.le
  exact (ht.trans_lt he).trans_eq (by ring)

end Return

end PMix.Fixed
