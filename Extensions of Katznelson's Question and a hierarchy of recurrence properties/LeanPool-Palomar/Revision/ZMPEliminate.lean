module
public import Revision.ZMPOrtho
public import Revision.AHandle
public import Revision.APlanePower

/-! Decaying correlations annihilate all bounded quiet derivatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
theorem shield_gone (hv : Windows V) (x : B P.μ)
    (hg : ∀ᶠ n : ℤ in atTop, (B.state P.μ).m (onAlg P (b n) x*x) = 0) :
    Shields (B.state P.μ) (tests P V) x := by
  rintro _ ⟨y,hy,rfl⟩
  rw [← B.inner,deriv]
  have hz : P.power.Gone x.vec := by
    filter_upwards [hg] with n hn
    rwa [← B.inner,toU] at hn
  exact P.power.eliminate hv (Powers.Calm.diff (show P.power.Calm V y.vec from hy)) hz
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
