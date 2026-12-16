module
public import Katznelson.Force
public import Katznelson.Ergodic
public import Mathlib.MeasureTheory.Measure.Support

/-! Topological supports for the limiting graph laws. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped ENNReal

/-- Proposition 14.2 with inclusion of topological supports. The convergence
is in the topology on Borel probabilities, i.e. weak convergence. -/
theorem forced_support {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (D : Archive) (T : System X) (p : Profile) (L : ℕ → ℕ) {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : Available D L η p) :
    ∃ μ : ProbabilityMeasure X, Ergodic (T 1) (μ : Measure X) ∧
      ∀ k, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (∀ᶠ i in atTop, D.question (φ i) = k) →
      ∀ ν : ProbabilityMeasure (X × X),
        Tendsto (fun i => graphLaw T μ (L (φ i))) atTop (𝓝 ν) →
        (ν : Measure (X × X)).support ⊆ D.relation T k (p k) := by
  obtain ⟨μ,he,hc⟩ := force D T p L hη h
  exact ⟨μ,he.generator,fun k φ ht hk ν hν =>
    Measure.support_subset_of_isClosed (D.relation_closed T k (p k)) (hc k φ ht hk ν hν)⟩

end Katznelson.Paper
end
