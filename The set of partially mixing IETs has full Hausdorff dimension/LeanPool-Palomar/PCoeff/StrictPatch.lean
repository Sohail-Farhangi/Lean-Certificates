module

public import PCoeff.WidthRays
public import PCoeff.MassEast

/-! # A suspension section with strict inequalities and positive finite volume -/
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


def strictBase (r : Rows (Fin k)) :=
  {z ∈ interior (Suspend.cone r) | total r z = 1}

theorem strict_sub : strictBase r ⊆ baseSet r :=
  fun _ h ↦ ⟨interior_subset h.1,h.2⟩

include hs in
theorem strict_patch : Patch (total r) (strictBase r) := by
  refine ⟨isOpen_interior.measurableSet.inter
    (measurableSet_eq_fun (total r).continuous_of_finiteDimensional.measurable measurable_const),
    fun _ hx ↦ hx.2,?_⟩
  refine measure_ne_top_of_subset
    (show Sector.cut (total r) (strictBase r) 1 ⊆ Metric.closedBall 0 1 from ?_)
    measure_closedBall_lt_top.ne
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have he := dir_restore (total r) hx.2.1.ne'
  calc
    ‖x‖ = ‖total r x • dir (total r) x‖ := congrArg norm he.symm
    _ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg hx.2.1.le]
      exact (mul_le_of_le_one_right hx.2.1.le (norm_of_base hs (strict_sub hx.1))).trans hx.2.2

end Return

end PMix.Fixed
