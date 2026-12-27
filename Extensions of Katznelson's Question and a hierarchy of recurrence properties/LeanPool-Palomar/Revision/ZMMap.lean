module
public import Revision.ZMPull

/-! Functoriality and integration for pullbacks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
namespace B
variable {Ω'' : Type} [MeasurableSpace Ω''] {ξ : Measure Ω''} {f : Ω → Ω'} {g : Ω' → Ω''}
theorem pull_comp (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν ξ)
    (x : B ξ) : pull hf (pull hg x) = pull (hg.comp hf) x := by
  apply B.ext
  exact (pull_ae hf _).trans (((pull_ae hg x).comp_tendsto
    hf.quasiMeasurePreserving.tendsto_ae).trans (pull_ae (hg.comp hf) x).symm)

theorem pull_id {a : Ω → Ω} (h : MeasurePreserving a μ μ) (he : ∀ x, a x = x)
    (x : B μ) : pull h x = x := by
  apply B.ext
  exact (pull_ae h x).trans (Eventually.of_forall fun z => congrArg x.rep (he z))

theorem pull_vec [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hf : MeasurePreserving f μ ν)
    (x : B ν) : (pull hf x).vec = Lp.compMeasurePreserving f hf x.vec := by
  apply Lp.ext
  exact ((pull hf x).ae.trans (pull_ae hf x)).trans ((Lp.coeFn_compMeasurePreserving x.vec hf).trans
    (x.ae.comp_tendsto hf.quasiMeasurePreserving.tendsto_ae)).symm

theorem pull_int [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : MeasurePreserving f μ ν) (x : B ν) : (state μ).m (pull hf x) = (state ν).m x := by
  rw [value,value,integral_congr_ae (pull_ae hf x)]
  have h := integral_map (μ:=μ) hf.measurable.aemeasurable
    (f:=x.rep) x.meas.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
