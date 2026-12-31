module

public import PMix.ProbeToken

/-! # Continuity layers approximate all measurable horizontal layers -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Variation PMix.Zip PMix.Isolation
variable {S : Set (Fin (n+1) × ℝ)} {E : Set C.Points}


theorem approx_token [IsFiniteMeasure C.area] (h : C.Layer E) (hm : MeasurableSet E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set (Fin (n+1) × ℝ), MeasurableSet S ∧ (C.area.map C.token) (frontier S) = 0 ∧
      C.area.real (E \ C.token ⁻¹' S) < ε ∧ C.area.real ((C.token ⁻¹' S) \ E) < ε := by
  obtain ⟨V,hv,rfl⟩ := C.express_token h hm
  let m := C.area.map C.token
  have hp : MeasurePreserving C.token C.area m := ⟨C.mtoken,rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric (Fin (n+1) × ℝ)
  obtain ⟨S,hs,hf,h₁,h₂⟩ := approx_open (m:=m) hv he
  refine ⟨S,hs.measurableSet,hf,?_,?_⟩
  · rw [← hp.measureReal_preimage (hv.diff hs.measurableSet).nullMeasurableSet] at h₁
    exact h₁
  rw [← hp.measureReal_preimage (hs.measurableSet.diff hv).nullMeasurableSet] at h₂
  exact h₂

end PMix.Sectors.Board.Rows
