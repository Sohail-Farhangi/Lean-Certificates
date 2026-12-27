module
public import Revision.ZMPCapture
public import Revision.ATypical

/-! Joint ergodicity identifies the invariant bounded functions with the scalars. -/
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
theorem rigid_scalar (he : P.ergodic) (x : B P.μ) (h : ∀ a, onAlg P a x = x) :
    x = algebraMap ℝ (B P.μ) ((B.state P.μ).m x) := by
  have hw (a : Pair) : ∀ᵐ z ∂P.μ, x.rep (P.S a z) = x.rep z := by
    have hs := along a x
    rw [h a] at hs
    exact hs.symm
  obtain ⟨z,hz,hu⟩ := ((typical he x.meas).and (ae_all_iff.mpr hw)).exists
  have hx : x.rep =ᵐ[P.μ] fun _ => x.rep z := by
    simp_rw [hu] at hz
    simp only [Set.range_const,closure_singleton,Set.mem_singleton_iff] at hz
    exact hz
  apply B.ext
  rw [B.value,integral_congr_ae hx,integral_const,probReal_univ,one_smul]
  exact hx.trans (B.const _ _).symm
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
