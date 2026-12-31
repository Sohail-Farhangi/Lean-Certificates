module

public import PCoeff.Orders

/-! # Exhausting the contributing orders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

/-- A cover is needed only for permutations admitting positive PM. -/
def Relevant (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ x, Normalized x ∧ hasPM (exchange π x)

structure Partition (k : ℕ) where
  index : Type
  finite : Fintype index
  inhabited : Nonempty index
  cls : index → Orders k
  cover : ∀ π : Equiv.Perm (Fin k), Relevant π → ∃ i, π ∈ cls i

namespace Partition
attribute [instance] finite inhabited
variable (A : Partition k)

theorem formula {F : Property} (h : ∀ T, F T → hasPM T) :
    dimension k g F = ⨆ i, inClass (A.cls i) g F := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ class_le)
  rw [dimension_eq]
  apply iSup_le
  intro π
  by_cases hh : (lengths π g F).Nonempty
  · obtain ⟨x,hx,_,ht⟩ := hh
    obtain ⟨i,hi⟩ := A.cover π ⟨x,hx,h _ ht⟩
    exact (order_le hi).trans (le_iSup (fun i ↦ inClass (A.cls i) g F) i)
  rw [Set.not_nonempty_iff_eq_empty.mp hh,dimH_empty]
  exact bot_le

end Partition

end PMix.Fixed
