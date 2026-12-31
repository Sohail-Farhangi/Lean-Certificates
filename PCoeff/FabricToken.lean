module

public import PCoeff.FabricFault
public import PCoeff.FabricSnapshots
public import PMix.ProbeToken
public import PMix.ProbeApprox

/-! # Continuity layers in a fixed label-height space -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Variation PMix.Zip PMix.Isolation
variable {S : Set (Fin (n+1) × ℝ)} {E : Set C.Points}


def token (a : C.Points) := (C.label a,C.ht a)

theorem mtoken : Measurable C.token := C.mlabel.prodMk C.mht

def tokenP (p : Plane) := C.token (C.put p.1 p.2)

theorem mtokenP : Measurable C.tokenP := C.mtoken.comp C.mput

theorem token_read (a : C.Points) : C.tokenP (C.read a) = C.token a := by
  have h : C.put (C.read a).1 (C.read a).2 = a := C.put_inside a
  rw [tokenP,h]

theorem token_layer (S : Set (Fin (n+1) × ℝ)) : C.Layer (C.token ⁻¹' S) := by
  intro p q hi hy
  simp only [mem_preimage,token,hi,hy]

theorem express_token (h : C.Layer E) (hm : MeasurableSet E) :
    ∃ S : Set (Fin (n+1) × ℝ), MeasurableSet S ∧ E = C.token ⁻¹' S := by
  refine ⟨(fun z : Fin (n+1) × ℝ ↦ C.leftMark z.1 z.2) ⁻¹' E,
    hm.preimage (measurable_from_prod_countable_right (C.leftMark_meas)),?_⟩
  ext a
  obtain ⟨hi,hy⟩ := C.leftMark_at (C.ht_in a)
  exact (h _ a hi hy).symm


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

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


end PMix.Fixed.Fabric.Sheet
end
