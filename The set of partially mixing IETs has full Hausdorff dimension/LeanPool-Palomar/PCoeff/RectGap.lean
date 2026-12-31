module

public import PCoeff.ReferenceGap

/-! # Conditional distortion on a rectangle of the actual section -/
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

open Rare
variable {b : ℝ} {w : Block r A J n}


include C M hs in
theorem mass_gap (hz : z ∈ tile w) (hu : U ⊆ tile w) (hm : MeasurableSet U)
    (hv : V ⊆ inlet r A) (hn : MeasurableSet V) :
    |pairedMass r U V - refValue r A z V * pairedMass r U (inlet r A)| ≤
      2*blur C M n * pairedMass r U (inlet r A) := by
  have ht := hu.trans (C.contained w)
  have P := (breadth_patch C).sub ht hm
  have Q := inlet_patch C hs
  have G := return_positive C hs
  let _ := Q.small
  let _ := (Q.sub hv hn).small
  have h := weight_int P Q G.pos (G.sub ht Set.Subset.rfl).bound
  have h' := weight_int P (Q.sub hv hn) G.pos (G.sub ht hv).bound
  refine integrated_gap h'.integral_prod_left h.integral_prod_left ?_
  filter_upwards [rays_ae _ P.meas] with x hx
  exact reference_gap C M hs (hu hx) hz hv hn

include C M hs in
theorem rect_gap (hz : z ∈ tile w) (hu : U ⊆ tile w) (hm : MeasurableSet U)
    (hv : V ⊆ inlet r A) (hn : MeasurableSet V) :
    let μ := pairedLaw r A J
    |μ.real (U ×ˢ V) - refValue r A z V * μ.real (U ×ˢ inlet r A)| ≤
      2*blur C M n * μ.real (U ×ˢ inlet r A) := by
  have ht := hu.trans (C.contained w)
  dsimp only
  rw [law_mass C hs ht hm hv hn,law_mass C hs ht hm Set.Subset.rfl (inlet_patch C hs).meas,
    ← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (raw_pos C hs)]
  exact div_le_div_of_nonneg_right (mass_gap C M hs hz hu hm hv hn) (raw_pos C hs).le

end Return

end PMix.Fixed
