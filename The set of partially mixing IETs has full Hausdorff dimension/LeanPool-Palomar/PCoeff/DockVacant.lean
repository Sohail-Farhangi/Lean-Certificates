module

public import PCoeff.DockLong
public import PCoeff.LawRear

/-! # The marginal law sees every positive-volume piece of the inlet -/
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
theorem inlet_null (C : Return.Cut r A J) (hs : Standard r) {E : Set (Space k)}
    (he : E ⊆ inlet r A) (hm : MeasurableSet E) (hn : pairedLaw r A J (slice J ×ˢ E) = 0) :
    volume (Sector.cut (total r) E 1) = 0 := by
  have h₁ := breadth_patch C
  have h₂ := (inlet_patch C hs).sub he hm
  have h₃ := (return_positive C hs).sub (Set.Subset.refl _) he
  have ht := (compare_mass h₁ h₂ h₃ (fun _ hx _ hy ↦
    (area_range C hs hx.2 (inlet_source (he hy))).2)).1
  have hb := law_mass C hs (Set.Subset.refl _) h₁.meas he hm
  rw [measureReal_def,hn,ENNReal.toReal_zero] at hb
  have hg : fullMass (breadth k) (total r) (row r) (slice J) E = 0 :=
    (div_eq_zero_iff.mp hb.symm).resolve_right (raw_pos C hs).ne'
  have hh : 0 < (rays (breadth k) (slice J)).real Set.univ := by
    rw [measureReal_def,width_rays (U:=slice J) (fun _ h ↦ h.2) h₁.meas,
      Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos C.base_pos.ne' (measure_ne_top _ _)
  rw [hg,measureReal_def (μ:=rays (total r) E),rays_univ] at ht
  by_contra he'
  exact (mul_pos hh (ENNReal.toReal_pos he' h₂.finite)).not_ge ht

end Dock
end PMix.Fixed
