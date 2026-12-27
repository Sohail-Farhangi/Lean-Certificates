module
public import Revision.UFCyclic
public import Revision.Prescribe

/-! The actual open test in (19.5) for all positive powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Hull Motion ZeroCase

theorem captures {X : Set Ω} [CompactSpace X] (C : ZeroCase.Record X) :
    Captures C.S (go C.T 1) (go C.T 1) := by
  let f : C(X,Spin) := ⟨fun x => x.val 0,(continuous_apply _).comp continuous_subtype_val⟩
  have hc := ((ContinuousMap.continuous_postcomp f).comp (Motion.emb (Y:=X)).continuous.fst)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp (hc.tendsto (go C.T 1))
  have he := Metric.tendstoUniformly_iff.mp hu (1/4) (by norm_num)
  refine ⟨_,he,fun n hn h => ⟨hn,fun x hx => ?_⟩⟩
  have ha := h ⟨x,hx⟩
  simp only [Function.comp_apply,go_pow] at ha
  rw [dist_comm] at ha
  change dist (x (0+(n:ℤ))) (x (0+(1:ℤ))) < _ at ha
  simpa only [zero_add] using ha

end Katznelson.Lifting
end
