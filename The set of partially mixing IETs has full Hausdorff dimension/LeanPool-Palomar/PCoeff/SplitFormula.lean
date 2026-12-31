module

public import PCoeff.SplitCharts
public import PCoeff.FromNecessary

/-! # Class formula with the geometric input discharged -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset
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


variable {X : Type} (W : ℝ → Window (Gaps r A J) X) (R : Orders k)

theorem upper (B : Boundary C M W) (hs : Standard r)
    (hR : presents R r) (h : Necessary W) :
    (sectionOf C M W B).Cover R := by
  have hu := from_necessary C M W R B hs hR h
  exact (sectionOf C M W B).from_excision R C.rank (atlas C M hs)
    ((sectionOf C M W B).exclude R _ hu)

theorem formula (B : Boundary C M W) (hs : Standard r) (hc : Clean (A++J))
    (hR : presents R r) (h : Necessary W) {π : Equiv.Perm (Fin k)} (hπ : π ∈ R)
    {g : Bool} (hl : (sectionOf C M W B).Calibration (charts C M hs hc) π g) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      inClass R g (both u) = inClass R false (pm u) ∧
      (inClass R false (pm u)).toReal = Section.rhs (k:=k) (Pressure.root (gauge C M) W u) :=
  (sectionOf C M W B).by_coding R C.rank hπ (atlas C M hs) (charts C M hs hc)
    (from_necessary C M W R B hs hR h) hl

end Return

end PMix.Fixed
