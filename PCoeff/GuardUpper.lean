module

public import PCoeff.GuardExclusion
public import PCoeff.SplitFormula

/-! # The upper transfer only needs the boundary estimates and the finite guard -/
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


variable {X : Type} (W : ℝ → Window (Gaps r A J) X)

def Guarded : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j, ∀ w : Block r A J (2*j+1), (W u).forced j w → guard u w

include C hs in
theorem necessary (h : Guarded W) : Necessary W := by
  filter_upwards [h,self_mem_nhdsWithin] with u hw hu
  intro p hp y hy hm ξ Z ht hh j w hf
  exact guard_exclusion C hs hp hy hm (le_of_lt hu) ht hh w (hw j w hf)

theorem guard_upper (B : Boundary C M W) (hs : Standard r)
    {R : Orders k} (hR : presents R r) (h : Guarded W) :
    (sectionOf C M W B).Cover R := upper C M W R B hs hR (necessary C hs W h)

end Return

end PMix.Fixed
