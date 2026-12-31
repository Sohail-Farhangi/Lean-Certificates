module

public import PCoeff.SplitDepth
public import PCoeff.ReverseThin

/-! # A duration cutoff uniform over the opposite endpoint -/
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


def boost (H : Block r A J 1) (y : Space k) := total r (undo (spell H) y)

include C hs

theorem boost_one (hy : y ∈ source r A) (H : Block r A J 1) : 1 ≤ boost H y := by
  have hi := source_base C hs hy
  exact hi.2.ge.trans (total_mono (C.loop H) hs.1 hi.1)

theorem boost_cmp (hy : y ∈ source r A) (hz : z ∈ source r A)
    (H : Block r A J 1) :
    (Speed.length A)⁻¹ * boost H y ≤ boost H z := by
  have hi := source_base C hs hy
  have hh := total_bound (C.loop H) hs.1 hi.1
  rw [hi.2,mul_one] at hh
  exact (mul_le_mul_of_nonneg_left hh (fee_pos C).le).trans (dual_floor C hs H hz)

theorem boost_min (hz : z ∈ source r A) (H : Block r A J 1) (i : Fin k) :
    (Speed.length A)⁻¹ * boost H z ≤ height r (undo (spell H) z) i := by
  have he := source_floor C hs (reverse_range C hs H hz).1 i
  change (Speed.length A)⁻¹ ≤ row r ((boost H z)⁻¹ • undo (spell H) z) i at he
  rw [map_smul,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀
    (zero_lt_one.trans_le (boost_one C hs hz H)),mul_comm] at he
  exact he

end Return

end PMix.Fixed
