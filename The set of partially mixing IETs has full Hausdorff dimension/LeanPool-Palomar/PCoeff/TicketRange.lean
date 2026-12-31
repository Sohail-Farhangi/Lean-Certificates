module

public import PCoeff.ReturnLaw
public import PCoeff.Ticket

/-! # Comparing a cylinder probability with its normalized forward volume -/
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


def sectionRatio (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  (coneVolume k).real (slice J) * (rays (total r) (inlet r A)).real Set.univ /
    (rawJoint r A J).real Set.univ

include C hs

theorem ratio_positive : 0 < sectionRatio r A J := by
  let _ := (inlet_patch C hs).small
  exact div_pos (mul_pos (coneVolume_real_pos C.base_pos)
    (ENNReal.toReal_pos (inlet_pos C hs).ne' (measure_ne_top _ _))) (raw_pos C hs)

theorem ticket_range (w : Block r A J n) :
    let t := sectionRatio r A J * (coneNormal C.br.base).real (tile w)
    t ≤ ticket w ∧ ticket w ≤ ((Speed.length A)⁻¹ ^ k)⁻¹ * t := by
  have ht := (breadth_patch C).sub (C.contained w) (C.meas w)
  have hh := compare_mass ht (inlet_patch C hs)
    ((return_positive C hs).sub (C.contained w) Set.Subset.rfl)
    (fun _ hx _ hy ↦ (area_range C hs hx.2 (inlet_source hy)).2)
  have he : (rays (breadth k) (tile w)).real Set.univ =
      (coneVolume k).real (tile w) := by
    rw [width_rays (U:=tile w) (fun _ h ↦ h.2) (C.meas w),measureReal_def,
      Measure.restrict_apply_univ]
    rfl
  rw [he] at hh
  have h0 := (coneVolume_real_pos C.base_pos).ne'
  have hf : sectionRatio r A J * (coneNormal C.br.base).real (tile w) =
      (coneVolume k).real (tile w) * (rays (total r) (inlet r A)).real Set.univ /
        (rawJoint r A J).real Set.univ := by
    rw [sectionRatio,coneNormal_real,← C.base]
    rw [div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ _ ((coneVolume k).real _)⁻¹,
      mul_inv_cancel₀ h0,one_mul,mul_comm]
  dsimp only
  rw [hf,ticket,law_mass C hs (C.contained w) (C.meas w) Set.Subset.rfl (inlet_patch C hs).meas,
    ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hh.1 (raw_pos C hs).le,
    div_le_div_of_nonneg_right hh.2 (raw_pos C hs).le⟩

end Return

end PMix.Fixed
