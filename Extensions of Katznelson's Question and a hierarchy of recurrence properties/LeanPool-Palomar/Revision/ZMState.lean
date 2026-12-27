module
public import Revision.ZMVector

/-! The state is integration and the resulting quadratic form is the L² norm. -/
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
variable (μ) [IsProbabilityMeasure μ]
def state : State (B μ) where
  m := (innerSL ℝ (1 : B μ).vec).toLinearMap.comp (lin μ)
  one := by
    change ⟪(1 : B μ).vec,(1 : B μ).vec⟫ = 1
    rw [pair,one_mul,integral_congr_ae (one μ)]
    simp
  pos := by
    intro x hx
    change 0 < ⟪(1 : B μ).vec,(x*x).vec⟫
    rw [pair,one_mul,← pair,real_inner_self_eq_norm_sq]
    have hn : x.vec ≠ 0 := fun he => hx (injective (he.trans vec_zero.symm))
    positivity

variable {μ}
theorem value (x : B μ) : (state μ).m x = ∫ a, x.rep a ∂μ := by
  change ⟪(1 : B μ).vec,x.vec⟫ = _
  rw [pair,one_mul]
theorem inner (x y : B μ) : ⟪x.vec,y.vec⟫ = (state μ).m (x*y) := by rw [value,pair]
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
