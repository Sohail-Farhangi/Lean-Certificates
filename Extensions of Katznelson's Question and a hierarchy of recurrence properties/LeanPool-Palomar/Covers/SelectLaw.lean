module
public import Covers.Identify
public import Katznelson.Statements

/-! Selection of forced laws on any compact metrizable system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory

open scoped ENNReal
variable {A : ℕ → Archive} {R : Set ℕ} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞}
  {S : Set Profile}

theorem necessary (d : Directed A R) (he : ∑' i, η i ≠ ∞)
    (h : ∀ p ∈ S, Available A L η p) : Necessary R S := by
  intro X τ c m b a n T hm hr
  exact d.cardinal hm hr he h

theorem select {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X)
    (he : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available A L η p) :
    ∃ f : S → ProbabilityMeasure X, (∀ p, T.ErgodicLaw (f p)) ∧
      ∀ p, Good A T L p.val (f p) := by
  choose f hf hg using fun p : S => (h p.val p.property).force he T
  exact ⟨f,hf,hg⟩

end Katznelson.Eleven
end
