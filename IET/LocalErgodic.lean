module

public import IET.LocalPath
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Existence of an ergodic law on the compact marked path space

The image of the invariant probabilities by their integration functionals
is a compact subset of a real locally convex space. An extreme point
there gives an extreme invariant probability in the measure cone.
-/

@[expose] public section
noncomputable section
namespace IET.Chart

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [MetrizableSpace X] [CompactSpace X] [Nonempty X]

theorem ergodic_law {f : X → X} (hf : Continuous f) :
    ∃ μ : Measure X, Ergodic f μ ∧ IsProbabilityMeasure μ := by
  let S : Set (ProbabilityMeasure X) := {μ | MeasurePreserving f μ μ}
  let L (μ : ProbabilityMeasure X) (φ : X →ᵇ ℝ) := ∫ x, φ x ∂(μ : Measure X)
  have hS : IsClosed S := by
    have he : S = {μ : ProbabilityMeasure X | μ.map f = μ} := by
      ext μ
      change MeasurePreserving f μ μ ↔ _
      exact ⟨fun h => Subtype.ext h.map_eq, fun h => ⟨hf.measurable,
        congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X)) h⟩⟩
    rw [he]
    exact isClosed_eq (ProbabilityMeasure.continuous_map hf) continuous_id
  have hL : Continuous L := continuous_pi fun φ =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  obtain ⟨μ,hμ,_,hμ'⟩ := exists_measurePreserving_probabilityMeasure hf
  have hn : (L '' S).Nonempty := ⟨_, ⟨μ,hμ'⟩, hμ, rfl⟩
  obtain ⟨_,⟨ν,hν,rfl⟩,hex⟩ := (hS.isCompact.image hL).extremePoints_nonempty hn
  refine ⟨ν, Ergodic.of_mem_extremePoints ⟨⟨hν, inferInstance⟩, ?_⟩, inferInstance⟩
  rintro μ₁ ⟨h₁,p₁⟩ μ₂ ⟨h₂,p₂⟩ ⟨a,b,ha,hb,hab,he⟩
  have ha' : a ≠ ∞ := ne_of_lt (lt_of_le_of_lt (le_add_right (le_refl a) : a ≤ a + b)
    (hab ▸ ENNReal.one_lt_top))
  have hb' : b ≠ ∞ := ne_of_lt (lt_of_le_of_lt (le_add_left (le_refl b) : b ≤ a + b)
    (hab ▸ ENNReal.one_lt_top))
  have hl : L ⟨μ₁,p₁⟩ = L ν := by
    apply hex (show L ⟨μ₁,p₁⟩ ∈ L '' S from ⟨_,h₁,rfl⟩)
      (show L ⟨μ₂,p₂⟩ ∈ L '' S from ⟨_,h₂,rfl⟩)
    refine ⟨a.toReal,b.toReal,ENNReal.toReal_pos ha.ne' ha',ENNReal.toReal_pos hb.ne' hb',?_,?_⟩
    · rw [← ENNReal.toReal_add ha' hb',hab,ENNReal.toReal_one]
    funext φ
    change a.toReal • (∫ x, φ x ∂μ₁) + b.toReal • (∫ x, φ x ∂μ₂) = ∫ x, φ x ∂(ν : Measure X)
    rw [← he, integral_add_measure ((φ.integrable μ₁).smul_measure ha')
      ((φ.integrable μ₂).smul_measure hb'), integral_smul_measure, integral_smul_measure]
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun φ => congrFun hl φ)

namespace marked

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [MeasurableSpace A] [BorelSpace A] (S : X → A → X → Prop)

theorem ergodic (h : ∀ a, IsClosed {x : X × X | S x.1 a x.2}) (hs : ∀ x, ∃ a y, S x a y) :
    ∃ μ : Measure (Orbit (marked S)), Ergodic (Orbit.shift (marked S)) μ ∧
      IsProbabilityMeasure μ := by
  obtain ⟨a,_⟩ := hs (Classical.arbitrary X)
  let _ : Nonempty A := ⟨a⟩
  let _ : CompactSpace (Orbit (marked S)) :=
    isCompact_iff_compactSpace.mp (Orbit.closed _ (closed S h)).isCompact
  let _ : Nonempty (Orbit (marked S)) := Orbit.nonempty _ (closed S h) fun x => by
    obtain ⟨b,y,hy⟩ := hs x.1
    exact ⟨(y,b),hy⟩
  let _ : MetricSpace X := metrizableSpaceMetric _
  let _ : MetricSpace A := metrizableSpaceMetric _
  let _ : MetrizableSpace (Orbit (marked S)) := Topology.IsEmbedding.subtypeVal.metrizableSpace
  exact ergodic_law (Orbit.shift (marked S)).continuous

end marked

end IET.Chart
end
