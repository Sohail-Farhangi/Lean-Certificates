module
public import Revision.EFuture

/-! Integer blocks and the gap condition in Proposition 29.2. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


def block (Z : Process) (A : Set Z.Y) (I : Finset ℤ) :=
  {x | ∀ j ∈ I, Z.R j x ∈ A}

def spaced (m : ℕ) (I : Finset ℤ) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → i+(m:ℤ) ≤ j

theorem block_meas {M : MeasurableSpace Z.Y} {I : Finset ℤ}
    (h : ∀ j ∈ I, MeasurableSet[M] (tr Z j A)) :
    MeasurableSet[M] (block Z A I) := by
  have he : block Z A I = ⋂ j ∈ I, tr Z j A := by ext x; simp [tr,block]
  rw [he]
  exact MeasurableSet.biInter I.countable_toSet h

end Katznelson.TailBound
end
