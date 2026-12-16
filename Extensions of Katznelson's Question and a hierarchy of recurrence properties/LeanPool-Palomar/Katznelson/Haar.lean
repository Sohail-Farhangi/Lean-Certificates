module
public import Katznelson.FiniteInput
public import Katznelson.Extreme
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Lemma 11.1. A coupling with one discrete marginal is given by
the measures of its individual slices. The masses below are joint
masses, not conditional probabilities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

instance : MeasurableSpace Spin := borel Spin
instance : BorelSpace Spin := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts Spin :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def law : Measure Spin := Measure.haarMeasure whole

instance : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self (K₀ := whole)⟩
instance : law.IsMulLeftInvariant := by unfold law; infer_instance

variable {m : ℕ}

def Coupled (μ : Measure Spin) (f : Fin m → Spin) (δ α : ℝ) : Prop :=
  ∃ K : Fin m → Measure Spin, (∀ l, IsFiniteMeasure (K l)) ∧
    (∀ l, (K l).real Set.univ = 1/(m:ℝ)) ∧
    (∑ l, K l) = μ ∧ (∑ l, (K l).real {y | δ ≤ dist (f l) y}) < α

def Good (r : Torus → Spin) (m : ℕ) (δ α : ℝ) :=
  Continuous r ∧ (∀ t u : Torus, ‖u‖ ≤ 1/(m:ℝ) → dist (r (t+u)) (r t) < δ) ∧
  ∀ t : Torus, Coupled law (fun l : Fin m => r (t + l.val • root m)) δ α

end Katznelson.Spacer
end
