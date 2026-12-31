module

public import PMix.SectorDiagonal

/-! # Passing from two families of time maps to a countable family of words -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
variable {X I : Type*}

def run (f : I → Equiv.Perm X) : List I → X → X
  | [] => id
  | i :: w => run f w ∘ f i

theorem run_append (f : I → Equiv.Perm X) (v w : List I) (x : X) :
    run f (v ++ w) x = run f w (run f v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih => exact ih (f i x)

theorem run_moves (f : I → Equiv.Perm X) : Moves (run f) :=
  ⟨⟨[],fun _ ↦ rfl⟩,fun v w ↦ ⟨v++w,run_append f v w⟩⟩

variable [MeasurableSpace X] {f : I → Equiv.Perm X}

theorem run_measurable (hf : ∀ i, Measurable (f i)) (w : List I) : Measurable (run f w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (hf i)

theorem run_preserving {ν : Measure (X × X)}
    (hf : ∀ i, MeasurePreserving (Prod.map (f i) (f i)) ν ν)
    (w : List I) : MeasurePreserving (Prod.map (run f w) (run f w)) ν ν := by
  induction w with
  | nil => exact MeasurePreserving.id ν
  | cons i w ih => exact ih.comp (hf i)

end PMix.Sectors
