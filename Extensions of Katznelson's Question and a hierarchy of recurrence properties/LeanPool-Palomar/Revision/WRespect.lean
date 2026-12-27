module
public import Revision.WAverage

/-! Empirical measures commute with continuous equivariant maps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

omit [CompactSpace X] in
theorem push {g : X → X} (hg : Continuous g) (he : ∀ i x, g (T i x) = T i (g x))
    (x : X) (n : ℕ) : (T.orbitLaw (point x) n).map g = T.orbitLaw (point (g x)) n := by
  unfold System.orbitLaw
  rw [mix_map _ _ hg.measurable]
  congr 1
  ext1 i
  rw [System.translates,System.translates,point_map (T.cont _).measurable,
    point_map (T.cont _).measurable,point_map hg.measurable,he]

omit [CompactSpace X] in
theorem preserve [MetrizableSpace X] {g : X → X} (hg : Continuous g)
    (he : ∀ i x, g (T i x) = T i (g x))
    {x : X} (hx : Tendsto (T.orbitLaw (point x)) atTop (𝓝 μ))
    (hy : Tendsto (T.orbitLaw (point (g x))) atTop (𝓝 μ)) : μ.map g = μ := by
  have ht := ((ProbabilityMeasure.continuous_map hg).tendsto μ).comp hx
  exact tendsto_nhds_unique (ht.congr (push T hg he x)) hy

end Generic

end Katznelson.Lifting
end
