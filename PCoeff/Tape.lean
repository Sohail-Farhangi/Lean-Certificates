module

public import PCoeff.Window
public import PCoeff.Volumes

/-! # Finite segments of a bilateral itinerary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Tape
open Pressure
variable {ι : Type} {j n m : ℕ} {l i : ℤ}


abbrev Path (ι : Type) := ℤ → ι

def part (ξ : Path ι) (l : ℤ) (n : ℕ) : Word ι n := fun a ↦ ξ (l+a.val)

theorem full [Nonempty ι] (w : Word ι n) : ∃ ξ : Path ι, ∃ i : ℤ, Reads id ξ i w := by
  classical
  let ξ : Path ι := fun l ↦ if h : l.toNat < n then w ⟨l.toNat,h⟩ else Classical.arbitrary ι
  refine ⟨ξ,0,fun a ↦ ?_⟩
  simp [ξ,a.isLt]

theorem part_read (ξ : Path ι) (l : ℤ) (n : ℕ) : Reads id ξ l (part ξ l n) := fun _ ↦ rfl

theorem part_add (ξ : Path ι) (l : ℤ) (n m : ℕ) :
    part ξ l (n+m) = Fin.append (part ξ l n) (part ξ (l+n) m) := by
  funext a
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) a
  · simp [part]
  simp [part,add_assoc]

end Tape
end PMix.Fixed
