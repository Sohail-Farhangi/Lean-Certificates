module

public import PCoeff.InletBranch
public import PCoeff.AreaRange

/-! # Disjointness and positive pairing for the return domain -/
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


include C hs

theorem rear_back (w : Block r A J n) : rear w ⊆ back (List.ofFn w) := by
  rw [rear_image C hs]
  rintro _ ⟨x,hx,rfl⟩
  have hl := C.left.append (C.loop w)
  have hp := (strict_branch hs.1 hl).pos _ hx
  apply past_smul _ (inv_pos.mpr hp)
  change product ℝ (A++spell w) *ᵥ undo (A++spell w) x ∈ interior (Suspend.cone r)
  rw [cancel hl]
  exact hx.1

include hc in
theorem rear_disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun w : Block r A J n ↦ rear w)) :=
  fun i j he ↦ (back_separate C hs.1 hc n he).mono (rear_back C hs i) (rear_back C hs j)

theorem return_positive :
    Sector.Positive (slice J) (inlet r A) (row r) (Speed.length A)⁻¹ :=
  ⟨(C.pos_inv A).1,fun _ hx _ hy ↦ (area_range C hs hx.2 (inlet_source hy)).1⟩

end Return

end PMix.Fixed
