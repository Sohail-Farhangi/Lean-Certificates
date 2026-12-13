module
public import Szemeredi.GraphFull
public import Szemeredi.ArrayRelative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

open ProbabilityTheory MeasurableSpace
/-! # The hierarchy assumptions and their independent-seed realization -/

abbrev Face (d : ℕ) := {s : Finset (Fin d) // s ≠ Finset.univ}

def opposite {d : ℕ} (r : Fin d) : Face d :=
  ⟨Finset.univ.erase r,fun he => (Finset.notMem_erase r Finset.univ)
    (he.symm ▸ Finset.mem_univ r)⟩

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y]

abbrev coordinate (Y : Type) [m : MeasurableSpace Y] (j : J) : MeasurableSpace (Cell J Y) :=
  m.comap (fun z => z j)

abbrev field (Y : Type) [MeasurableSpace Y] (S : Set J) : MeasurableSpace (Cell J Y) :=
  Seeds.localField (coordinate Y) S

structure Hierarchy (ρ ω : ProbabilityMeasure (Cell J Y)) : Prop where
  relative : ∀ j, Seeds.RelativeTo (ρ : Measure (Cell J Y)) (coordinate Y j)
    (field Y {i | ¬ j ≤ i}) (field Y (Iio j))
  restrict : ∀ j i, i ≤ j → ∃ f : Y → Y, Measurable f ∧
    (∀ᵐ z ∂(ρ : Measure (Cell J Y)), z i = f (z j)) ∧
    (∀ᵐ z ∂(ω : Measure (Cell J Y)), z i = f (z j))
  agree : ∀ j, (ρ : Measure (Cell J Y)).map (fun z => z j) =
    (ω : Measure (Cell J Y)).map (fun z => z j)

def Realization (ρ ω : ProbabilityMeasure (Cell J Y)) : Prop :=
  ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (m : J → MeasurableSpace Ω)
      (α β : ProbabilityMeasure Ω) (f : Ω → Cell J Y),
    (∀ j, m j ≤ m₀) ∧ (∀ j, @CountablyGenerated Ω (m j)) ∧
    iIndep m (α : Measure Ω) ∧
    (∀ j A, MeasurableSet[Seeds.localField m (Iic j)] A → (β : Measure Ω) A = (α : Measure Ω) A) ∧
    (∀ j, Measurable[Seeds.localField m (Iic j)] (fun x => f x j)) ∧
    MeasurePreserving f (α : Measure Ω) (ρ : Measure (Cell J Y)) ∧
    MeasurePreserving f (β : Measure Ω) (ω : Measure (Cell J Y))

end Szemeredi.Graph
