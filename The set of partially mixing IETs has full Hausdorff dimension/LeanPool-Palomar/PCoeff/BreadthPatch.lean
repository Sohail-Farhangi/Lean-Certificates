module

public import PCoeff.WidthRays
public import PCoeff.MassEast

/-! # The width patch and its unimodular actions -/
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


include C in
theorem breadth_patch : Patch (breadth k) (slice J) := by
  have hm : MeasurableSet (slice J) := C.right.raw_open.measurableSet.inter
    (simplex_closed _).measurableSet
  refine ⟨hm,fun _ hx ↦ hx.2.2,?_⟩
  rw [← rays_univ,width_rays (U:=slice J) (fun _ h ↦ h.2) hm]
  exact measure_ne_top _ _

theorem breadth_growth (l : List (Arrow (Fin k))) (hx : x ∈ simplex k) :
    1 ≤ breadth k (product ℝ l *ᵥ x) := by
  rw [breadth_eq,← hx.2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (le_mul_of_one_le_left (hx.1 i) ((Order.entry_grow l i i).2 rfl)).trans ?_
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (Order.entry_grow l i j).1 (hx.1 j))
    (Finset.mem_univ i)

include C in
theorem breadth_branch (w : Block r A J n) :
    Sector.Branch (breadth k) (slice J) (Matrix.toLin' (product ℝ (spell w))) where
  inj := Function.LeftInverse.injective (fun x ↦ cancel' (C.loop w) x)
  vol := volume_matrix (C.loop w)
  ge _ hx := breadth_growth _ hx.2
  into _ hx := (width_apply C w hx).1

end Return

end PMix.Fixed
