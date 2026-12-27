module
public import Revision.ECycle

/-! In a nonempty block the clock determines its unique starting residue and forces spacing. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting
variable {m : ℕ} [NeZero m] {Z : Process} {B : Set Z.Y} {I : Finset ℤ}

def slice (m : ℕ) [NeZero m] (Z : Process) (B : Set Z.Y) : Set (clock m Z).Y :=
  B ×ˢ {(0:ZMod m)}

theorem slot {z : Z.Y × ZMod m} (h : z ∈ block (clock m Z) (slice m Z B) I) (i : ℤ)
    (hi : i ∈ I) : (i:ZMod m) + z.2 = 0 := (h i hi).2

theorem clock_spaced {z : Z.Y × ZMod m} (h : z ∈ block (clock m Z) (slice m Z B) I) :
    spaced m I := by
  intro i hi j hj hij
  have he := add_right_cancel ((slot h i hi).trans (slot h j hj).symm)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j m).mp he
  have hl := Int.le_of_dvd (show 0 < j-i by omega) hd
  omega

theorem clock_subset {z : Z.Y × ZMod m} (h : z ∈ block (clock m Z) (slice m Z B) I)
    (hn : I.Nonempty) :
    block (clock m Z) (slice m Z B) I ⊆ block Z B I ×ˢ {z.2} := by
  obtain ⟨i,hi⟩ := hn
  intro w hw
  exact ⟨fun j hj => (hw j hj).1,add_left_cancel ((slot hw i hi).trans (slot h i hi).symm)⟩

end Katznelson.TailBound
end
