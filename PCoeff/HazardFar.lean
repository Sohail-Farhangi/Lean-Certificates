module

public import PCoeff.MeshLead
public import PCoeff.HazardCaution

/-! # Tightness from the integrable envelope of fan widths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge.Strand

def far (p : Rows (Fin k)) (R : ℝ) :=
  {y ∈ bowl p | R < max (∑ m, y.1 m) (∑ m, |y.2 m|)}

theorem far_meas (p : Rows (Fin k)) (R : ℝ) : MeasurableSet (far p R) :=
  (bowl_meas ..).inter (measurableSet_lt measurable_const
    ((Finset.measurable_fun_sum _ fun m _ ↦ (measurable_pi_apply m).comp measurable_fst).max
      (Finset.measurable_fun_sum _ fun m _ ↦ ((continuous_apply m).comp continuous_snd).abs.measurable)))

theorem far_small (hp : p.Valid) (ho : (interior (Suspend.cone p)).Nonempty)
    (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ volume.real (far p R) < ε := by
  have ht : ∀ᵐ y ∂volume, ∀ᶠ R in atTop, y ∈ far p R ↔ y ∈ (∅ : Set (Joint k)) := by
    refine Eventually.of_forall fun y ↦ ?_
    filter_upwards [eventually_ge_atTop (max (∑ m, y.1 m) (∑ m, |y.2 m|))] with R hR
    exact iff_of_false (fun h ↦ hR.not_gt h.2) (Set.notMem_empty _)
  have hl := area_converges hp ho (far p) ∅ (far_meas p) (fun _ _ h ↦ h.1) ht
  have hh : areaOf (∅ : Set (Joint k)) = 0 := by simp [areaOf]
  rw [hh] at hl
  exact ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds he))).exists

end Hazard
end Prism
end PMix.Fixed
