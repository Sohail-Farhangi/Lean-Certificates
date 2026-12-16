module
public import Katznelson.GateTag

/-! A finite palette, independent of the cutoff. The address hypotheses refer only to integer digits and local moves if their carries vanish. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Carry Reading

abbrev Aux := Tags × (Bool → Label × Label)
abbrev Paint := Aux × Code

structure Canvas where
  cut : ℤ → Cut
  view : ℤ → View
  carry : ℤ → Tags

namespace Canvas
variable (C : Canvas)

def J (a : ℤ) : Aux := (C.carry a,aux (C.cut a) (C.view a))
def Z (a : ℤ) := tag (C.cut a) (C.view a)
def color (a : ℤ) : Paint := (C.J a,C.Z a)

def Addressed (a b : ℤ) (E : Set Record) (f : ℕ → ZMod 5) : Prop :=
  ∃ l : List Place, Keys (l.filterMap Place.key) ∧ b = a + displacement l ∧
    C.carry a = total l a ∧ C.carry b = total l b ∧
    (Direct l a → C.cut b = C.cut a ∧
      (∃ u, Comparison (C.cut a) E (C.view a) u (C.view b)) ∧
      ∀ t < (C.cut a).n, ((C.view b).w t : ZMod 5) - ((C.view a).w t : ZMod 5) = f t)

variable {C} {a b : ℤ} {E : Set Record} {f : ℕ → ZMod 5}

theorem decode (d : C.Addressed a b E f) (h : C.J b = C.J a) :
    C.Z b - C.Z a = ∑ i ∈ Finset.range (C.cut a).n, f i • value (C.cut a) (C.view a) i ∧
    ∀ r ∈ E, r.first < (C.cut a).n ∧ value (C.cut a) (C.view a) r.first = Reading.unit r.bit := by
  obtain ⟨l,hl,hd,ha,hb,hs⟩ := d
  have hg : C.carry b = C.carry a := congrArg Prod.fst h
  rw [ha,hb,hd] at hg
  obtain ⟨hk,⟨u,D⟩,hw⟩ := hs (carry_test l hl a hg)
  have he : aux (C.cut b) (C.view b) = aux (C.cut a) (C.view a) := congrArg Prod.snd h
  rw [hk] at he
  refine ⟨?_,fun r hr => ⟨r.lt.trans (D.reach r hr),?_⟩⟩
  · unfold Z
    rw [hk]
    exact increment (choice_same fun _ ht => D.unchanged he ht) hw
  rw [value,D.bit he hr]

end Canvas

end Katznelson.Palette
end
