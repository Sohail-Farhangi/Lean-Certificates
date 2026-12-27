module
public import Revision.ZMBases

/-! Pullback of bounded functions along a probability-preserving map. -/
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
variable {f : Ω → Ω'} (h : MeasurePreserving f μ ν)
def back (x : B ν) : B μ :=
  make μ (x.rep ∘ f) (x.meas.comp h.measurable)
    (by obtain ⟨c,hc⟩ := x.bound; exact ⟨c,fun a => hc _⟩)

theorem back_ae (x : B ν) : (back h x).rep =ᵐ[μ] (x.rep ∘ f) := make_rep

def pull : B ν →ₐ[ℝ] B μ where
  toFun := back h
  map_zero' := ext ((back_ae h _).trans
    (((zero ν).comp_tendsto h.quasiMeasurePreserving.tendsto_ae).trans (zero μ).symm))
  map_one' := ext ((back_ae h _).trans
    (((one ν).comp_tendsto h.quasiMeasurePreserving.tendsto_ae).trans (one μ).symm))
  map_mul' x y := by
    apply ext
    filter_upwards [back_ae h (x*y),h.quasiMeasurePreserving.ae (x.mul y),
      mul (back h x) (back h y),back_ae h x,back_ae h y] with a h1 h2 h3 h4 h5
    rw [h1,h3,h4,h5]
    exact h2
  map_add' x y := by
    apply ext
    filter_upwards [back_ae h (x+y),h.quasiMeasurePreserving.ae (x.add y),
      add (back h x) (back h y),back_ae h x,back_ae h y] with a h1 h2 h3 h4 h5
    rw [h1,h3,h4,h5]
    exact h2
  commutes' c := ext ((back_ae h _).trans
    (((const ν c).comp_tendsto h.quasiMeasurePreserving.tendsto_ae).trans (const μ c).symm))

theorem pull_ae (x : B ν) : (pull h x).rep =ᵐ[μ] (x.rep ∘ f) := back_ae h x
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
