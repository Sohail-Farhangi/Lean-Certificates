module
public import Revision.WRespect

/-! Compact right symmetries commuting with the frame dynamics. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X K : Type} [TopologicalSpace X] [Group K] [TopologicalSpace K]
    {T : System X}

structure Right (T : System X) (K : Type) [Group K] [TopologicalSpace K] where
  act : K → X → X
  cont : Continuous fun a : K × X => act a.1 a.2
  one : ∀ x, act 1 x = x
  mul : ∀ k l x, act (k*l) x = act l (act k x)
  commute : ∀ k j x, act k (T j x) = T j (act k x)

namespace Right
variable (s : Right T K)

theorem continuous (k : K) : Continuous (s.act k) :=
  s.cont.comp (continuous_const.prodMk continuous_id)

variable [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)

def stabilizer : Subgroup K where
  carrier := {k | μ.map (s.act k) = μ}
  one_mem' := by
    change μ.map (s.act 1) = μ
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,show s.act 1 = id from funext s.one,Measure.map_id]
  mul_mem' := by
    intro k l hk hl
    change μ.map (s.act k) = μ at hk
    change μ.map (s.act l) = μ at hl
    change μ.map (s.act (k*l)) = μ
    apply ProbabilityMeasure.toMeasure_injective
    have he := congrArg ProbabilityMeasure.toMeasure
      (show (μ.map (s.act k)).map (s.act l) = μ from by rw [hk,hl])
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (s.continuous l).measurable (s.continuous k).measurable] at he
    rwa [ProbabilityMeasure.toMeasure_map,
      show s.act (k*l) = s.act l ∘ s.act k from funext (s.mul k l)]
  inv_mem' := by
    intro k hk
    change μ.map (s.act k) = μ at hk
    change μ.map (s.act k⁻¹) = μ
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    conv_lhs => arg 2; rw [← hk,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (s.continuous _).measurable (s.continuous _).measurable,
      show s.act k⁻¹ ∘ s.act k = id from by ext x; simp [← s.mul,s.one],Measure.map_id]

end Right
end Generic

end Katznelson.Lifting
end
