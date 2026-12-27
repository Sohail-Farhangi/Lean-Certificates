module
public import Revision.EHSub
public import Revision.ECompare

/-! Zero KS entropy tested on all finite measurable observables, on consecutive intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting
def name (Z : Process) {A : Type} (f : Z.Y → A) (k : ℕ) (x : Z.Y) (i : Fin k) :=
  f (Z.R (i.val:ℤ) x)

def info (Z : Process) {A : Type} [Fintype A] (f : Z.Y → A) (k : ℕ) :=
  observableEntropy Z.μ (name Z f k)

def ZeroEntropy (Z : Process) := ∀ {A : Type} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (f : Z.Y → A), Measurable f →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, info Z f n ≤ (n:ℝ)*ε

variable {Z : Process} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : Z.Y → A}

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem name_meas (hf : Measurable f) (k : ℕ) : Measurable (name Z f k) :=
  Measurable.of_eval fun i => hf.comp (Z.mp i.val).measurable

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem name_iff {k : ℕ} {x y : Z.Y} : name Z f k x = name Z f k y ↔
    ∀ i : ℕ, i < k → f (Z.R i x) = f (Z.R i y) :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.isLt⟩

end Katznelson.TailBound
end
