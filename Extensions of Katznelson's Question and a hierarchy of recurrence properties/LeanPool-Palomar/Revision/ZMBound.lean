module
public import Revision.ZMBasic

/-! Essentially bounded measurable functions define elements of the algebra, with no dependence on a particular representative. -/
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
def make (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (hb : ∃ c : ℝ, ∀ a, ‖f a‖ ≤ c) : B μ := ⟨↑f,f,hf,hb,rfl⟩
theorem make_rep {f : Ω → ℝ} {hf : Measurable f} {hb : ∃ c : ℝ, ∀ a, ‖f a‖ ≤ c} :
    (make μ f hf hb).rep =ᵐ[μ] f := follows _ rfl

theorem realize (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ᵐ a ∂μ, ‖f a‖ ≤ c) :
    ∃ x : B μ, x.rep =ᵐ[μ] f := by
  let g := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  let h (a : Ω) := if ‖g a‖ ≤ c then g a else 0
  have hh : Measurable h := Measurable.ite (measurableSet_le hg.norm measurable_const)
    hg measurable_const
  have hm (a : Ω) : ‖h a‖ ≤ c := by
    unfold h
    split
    · assumption
    simpa
  refine ⟨make μ h hh ⟨c,hm⟩,make_rep.trans ?_⟩
  filter_upwards [hf.ae_eq_mk,hb] with a ha hb
  change f a = g a at ha
  unfold h
  rw [← ha,ite_eq_left hb]

variable [IsFiniteMeasure μ]
theorem mem (x : B μ) (p : ℝ≥0∞) : MemLp x.rep p μ := by
  obtain ⟨c,hc⟩ := x.bound
  exact MemLp.of_bound x.meas.aestronglyMeasurable c (Eventually.of_forall hc)
theorem int (x : B μ) : Integrable x.rep μ := (x.mem 1).integrable le_rfl
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
