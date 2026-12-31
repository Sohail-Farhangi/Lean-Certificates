module

public import PMix.SlideObservations
public import PMix.SlideMapLimit

/-! # Unique vertical invariance on every limiting surface -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


variable {ν σ : Measure (P.rows A 0).Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem obs_same (hv : (P.rows A 0).Invariant ν) (hs : (P.rows A 0).Invariant σ)
    (j : ℕ) : ν.map (P.observation A j) = σ.map (P.observation A j) := by
  let F := P.from_start A j
  let C := P.rows A 0
  let R := P.rows A j
  let E := F.invert C R
  ext s hm
  let Z := Return.unwrap C R (P.scale j) ⁻¹' (C.read ⁻¹' s)
  have hz : MeasurableSet Z := (hm.preimage C.read_meas).preimage (Return.borel C R _)
  have ht := hz.preimage R.mark_meas
  have hh := P.layer_eq A (j := j) (F.transport C R hv) (F.transport C R hs)
    ht (R.mark_layer Z)
  rw [Measure.map_apply E.symm.measurable ht,Measure.map_apply E.symm.measurable ht] at hh
  rw [Measure.map_apply (P.obs_meas A j) hm,Measure.map_apply (P.obs_meas A j) hm]
  exact hh

theorem vertical_unique (hv : (P.rows A 0).Invariant ν) (hs : (P.rows A 0).Invariant σ) :
    ν = σ := by
  have hh := map_limit (P.obs_meas A) (P.rows A 0).read_meas (P.obs_tends A) (P.obs_same A hv hs)
  ext s hm
  let C := P.rows A 0
  have ht := C.embed.measurableSet_image.mpr hm
  have he := congrArg (fun ρ ↦ ρ (C.read '' s)) hh
  simpa only [Measure.map_apply C.read_meas ht,preimage_image_eq _ C.read_inj] using he

end Path
end PMix.Reversal.Atlas
