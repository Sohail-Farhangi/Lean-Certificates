module
public import Revision.WRight
public import Revision.WSection

/-! The stabilizer of the ergodic frame law is closed, by continuity of parameterized integrals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X K : Type} [TopologicalSpace X] [Group K] [TopologicalSpace K]
    {T : System X}

namespace Right
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
  (s : Right T K) (μ : ProbabilityMeasure X)

omit [MetrizableSpace X] in
theorem law_continuous : Continuous (fun k => μ.map (s.act k)) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h (l : K) : ∫ y, g y ∂(μ.map (s.act l) : Measure X) =
      ∫ x, g (s.act l x) ∂(μ:Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (s.continuous l).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
  simp only [h]
  let f : C(K × X,ℝ) := ⟨_,g.continuous.comp s.cont⟩
  have ht : Continuous (fun u : C(X,ℝ) => ∫ x, u x ∂(μ : Measure X)) :=
    (LipschitzWith.of_dist_le_mul (K:=1) (fun a b => by simpa using int_lip a b μ)).continuous
  exact (ht.comp f.curry.continuous).tendsto k

theorem closed : IsClosed (s.stabilizer μ : Set K) :=
  isClosed_eq (s.law_continuous μ) continuous_const

end Right
end Generic

end Katznelson.Lifting
end
