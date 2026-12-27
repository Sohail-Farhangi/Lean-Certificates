module
public import Revision.EHShift
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! The ring of events determined by a finite initial part of the binary future. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting MeasurableSpace
open scoped Classical

def bit {X : Type} (A : Set X) (x : X) : Bool := if x ∈ A then true else false

theorem bit_meas {X : Type} [MeasurableSpace X] {A : Set X} (ha : MeasurableSet A) :
    Measurable (bit A) := measurable_const.ite ha measurable_const

variable (Z : Process) (A : Set Z.Y) (r : ℤ)

def ringC := {U : Set Z.Y | ∃ k, Determines (name Z (bit A) k ∘ Z.R r) (bit U)}

theorem ringC_ring : IsSetRing (ringC Z A r) := by
  constructor
  · exact ⟨0,fun x y _ => by simp [bit]⟩
  · rintro U V ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j,fun x y h => ?_⟩
    have h₁ := hi x y (longer (le_max_left i j) _ _ _ h)
    have h₂ := hj x y (longer (le_max_right i j) _ _ _ h)
    simp_all only [bit,Set.mem_union]
    grind
  rintro U V ⟨i,hi⟩ ⟨j,hj⟩
  refine ⟨max i j,fun x y h => ?_⟩
  have h₁ := hi x y (longer (le_max_left i j) _ _ _ h)
  have h₂ := hj x y (longer (le_max_right i j) _ _ _ h)
  simp_all only [bit,Set.mem_sdiff]
  grind

end Katznelson.TailBound
end
