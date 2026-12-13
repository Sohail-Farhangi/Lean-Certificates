module
public import Szemeredi.GraphHierarchy

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory
namespace Szemeredi.Graph

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y]

/-- Simultaneous seed realization on every coordinate family carrying
the same marginal in the two experiments. -/
def StrongRealization (ρ ω : ProbabilityMeasure (Cell J Y)) : Prop :=
  ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (m : J → MeasurableSpace Ω)
      (α β : ProbabilityMeasure Ω) (f : Ω → Cell J Y),
    (∀ j, m j ≤ m₀) ∧ (∀ j, @CountablyGenerated Ω (m j)) ∧
    iIndep m (α : Measure Ω) ∧
    (∀ S : Set J, (∀ A, MeasurableSet[field Y S] A →
      (ω : Measure (Cell J Y)) A = (ρ : Measure (Cell J Y)) A) →
      ∀ A, MeasurableSet[Seeds.localField m S] A → (β : Measure Ω) A = (α : Measure Ω) A) ∧
    (∀ j, Measurable[Seeds.localField m (Iic j)] (fun x => f x j)) ∧
    MeasurePreserving f (α : Measure Ω) (ρ : Measure (Cell J Y)) ∧
    MeasurePreserving f (β : Measure Ω) (ω : Measure (Cell J Y))

end Szemeredi.Graph
