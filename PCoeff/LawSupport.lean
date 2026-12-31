module

public import PCoeff.ReturnLaw

/-! # The paired law sees a full family of future cylinders -/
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


theorem law_abs :
    pairedLaw r A J ≪ (rays (breadth k) (slice J)).prod (rays (total r) (inlet r A)) := by
  intro E he
  rw [pairedLaw,Sector.law,Measure.smul_apply,smul_eq_mul]
  exact mul_eq_zero.mpr (Or.inr ((withDensity_absolutelyContinuous _ _) he))

include C hs in
theorem law_support : ∀ᵐ z ∂pairedLaw r A J, z.1 ∈ slice J ∧ z.2 ∈ inlet r A :=
  law_abs.ae_le (product_ae (breadth_patch C) (inlet_patch C hs))

include C in
theorem law_cover (n : ℕ) :
    ∀ᵐ z ∂pairedLaw r A J, ∃ w : Block r A J n, z.1 ∈ tile w := by
  have h₁ : coneVolume k ≪ coneNormal C.br.base :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have h₂ : ∀ᵐ x ∂rays (breadth k) (slice J), ∃ w : Block r A J n, x ∈ tile w := by
    have hp := (breadth_patch C).meas
    rw [width_rays (U:=slice J) (fun _ h ↦ h.2) hp]
    filter_upwards [ae_restrict_mem hp,ae_restrict_of_ae (h₁.ae_le (C.cover n))] with x hx hi
    exact Set.mem_iUnion.mp (hi hx)
  exact law_abs.ae_le (Measure.quasiMeasurePreserving_fst.ae h₂)

end Return

end PMix.Fixed
