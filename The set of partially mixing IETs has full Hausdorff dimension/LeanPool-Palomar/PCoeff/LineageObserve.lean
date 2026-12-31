module

public import PCoeff.LineageLong
public import PMix.ProbeObservations
public import PMix.ProbePull

/-! # Pullback of continuity observations at a deep scale -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


theorem obs_near {E : Set (P.rows A 0).Points} (hm : MeasurableSet E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ V : Set Plane, MeasurableSet V ∧ ∀ᶠ j in atTop,
      (P.rows A 0).area.real (E \ P.observation A j ⁻¹' V) < ε ∧
      (P.rows A 0).area.real ((P.observation A j ⁻¹' V) \ E) < ε := by
  let C := P.rows A 0
  have : IsProbabilityMeasure C.area := A.probability _
  have hp : MeasurePreserving C.read C.area (C.area.map C.read) := ⟨C.read_meas,rfl⟩
  have hs := C.embed.measurableSet_image.mpr hm
  obtain ⟨V,hv,hf,h₁,h₂⟩ := approx_open (m:=C.area.map C.read) hs he
  refine ⟨V,hv.measurableSet,?_⟩
  rw [← hp.measureReal_preimage (hs.diff hv.measurableSet).nullMeasurableSet,
    preimage_sdiff,preimage_image_eq _ C.read_inj] at h₁
  rw [← hp.measureReal_preimage (hv.measurableSet.diff hs).nullMeasurableSet,
    preimage_sdiff,preimage_image_eq _ C.read_inj] at h₂
  have ha : ∀ᵐ a ∂C.area, C.read a ∉ frontier V := by
    rw [Measure.map_apply C.read_meas isClosed_frontier.measurableSet] at hf
    rw [ae_iff]; simp only [not_not]; exact hf
  have ht := area_limit (M:=C.area) MeasurableSet.univ (measure_ne_top _ _)
    (fun j ↦ hm.diff (hv.measurableSet.preimage (P.obs_meas A j)))
    (hm.diff (hv.measurableSet.preimage C.read_meas)) (fun _ ↦ subset_univ _) (by
      filter_upwards [ha] with a h
      filter_upwards [fixed_event h (P.obs_tends A a)] with j hj
      exact and_congr Iff.rfl (not_congr hj))
  have hu := area_limit (M:=C.area) MeasurableSet.univ (measure_ne_top _ _)
    (fun j ↦ (hv.measurableSet.preimage (P.obs_meas A j)).diff hm)
    ((hv.measurableSet.preimage C.read_meas).diff hm) (fun _ ↦ subset_univ _) (by
      filter_upwards [ha] with a h
      filter_upwards [fixed_event h (P.obs_tends A a)] with j hj
      exact and_congr hj Iff.rfl)
  exact (ht.eventually (gt_mem_nhds h₁)).and (hu.eventually (gt_mem_nhds h₂))

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


theorem obs_layer (j : ℕ) (V : Set Plane) :
    (P.rows A j).Layer (Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹'
      (P.observation A j ⁻¹' V)) := by
  let C := P.rows A 0
  let R := P.rows A j
  let E := (P.from_start A j).invert C R
  change R.Layer (E ⁻¹' ((C.read ∘ E ∘ R.mark ∘ E.symm) ⁻¹' V))
  have he : E ⁻¹' ((C.read ∘ E ∘ R.mark ∘ E.symm) ⁻¹' V) =
      R.mark ⁻¹' (E ⁻¹' (C.read ⁻¹' V)) := by
    ext a
    simp only [mem_preimage,Function.comp_apply,E.symm_apply_apply]
  rw [he]
  exact R.mark_layer (E ⁻¹' (C.read ⁻¹' V))

end Path
end PMix.Lineage.Atlas
end
