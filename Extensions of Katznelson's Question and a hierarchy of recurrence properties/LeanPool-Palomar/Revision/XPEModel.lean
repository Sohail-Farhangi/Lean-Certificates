module
public import Revision.Proposition29
public import Revision.MProcess
public import Katznelson.Minimal

/-! Binary models retain all intersection probabilities on the nose. No minimality assumption. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound.Symbols
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Lifting MeasureTheory
open scoped ENNReal

abbrev Bits := ℤ → Fin 2
abbrev σ : System Bits := System.shift (Fin 2)
def atOne : Set Bits := {x | x 0 = 1}
theorem one_clopen : IsClopen atOne :=
  (isClopen_discrete ({1} : Set (Fin 2))).preimage (continuous_apply (0:ℤ))

variable {Z : Process} {A : Set Z.Y}
open scoped Classical
def read (Z : Process) (A : Set Z.Y) (y : Z.Y) : Bits := fun t =>
  if Z.R t y ∈ A then 1 else 0

theorem read_meas (h : MeasurableSet A) : Measurable (read Z A) :=
  Measurable.of_eval fun i => Measurable.ite ((Z.mp i).measurable h) measurable_const measurable_const

theorem read_eq (j : ℤ) (x : Z.Y) : read Z A (Z.R j x) = σ j (read Z A x) := by
  ext i
  simp [read,σ,System.shift,Z.add]

def law {Z : Process} {A : Set Z.Y} (h : MeasurableSet A) : ProbabilityMeasure Bits :=
  ⟨Z.μ.map (read Z A),⟨by rw [Measure.map_apply (read_meas h) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩

theorem read_mp (h : MeasurableSet A) : MeasurePreserving (read Z A) Z.μ (law h) :=
  ⟨read_meas h,rfl⟩

theorem inv (h : MeasurableSet A) : σ.InvariantLaw (law h) := by
  intro j
  refine ⟨(σ.cont j).measurable,?_⟩
  change Measure.map (σ j) (Measure.map _ Z.μ) = Measure.map _ Z.μ
  rw [Measure.map_map (σ.cont j).measurable (read_meas h),
    show σ j ∘ read Z A = read Z A ∘ Z.R j from funext fun y => (read_eq _ _).symm,
    ← Measure.map_map (read_meas h) (Z.mp j).measurable,(Z.mp j).map_eq]


end Katznelson.TailBound.Symbols
end
