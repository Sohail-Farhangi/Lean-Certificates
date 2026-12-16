module
public import Katznelson.Region

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M P : ℕ}

def Same (x y : V n M) := ∀ l, near (M^2) (x l) (y l) 0
variable {x y x' y' : V n M}

theorem Same.refl (x : V n M) : Same x x :=
  fun _ _ => ⟨Aligned.self le_rfl,Aligned.self le_rfl⟩
theorem Same.symm (h : Same x y) : Same y x := fun l => (h l).symm
theorem Same.trans (h : Same x y) (h' : Same y x') : Same x x' :=
  fun l => ((h l).trans (h' l)).mono (by norm_num)

theorem Same.move {s : Rates n} {d : Shift n} (hx : Same x x')
    (hy : Same y y') (h : Move s x y d) : Move s x' y' d := by
  obtain ⟨hd,r,hr⟩ := h
  exact ⟨hd,r,fun l hl =>
    (((hy.symm l).trans (hr l hl)).trans ((hx l).push s d)).mono (by simp)⟩

theorem Same.sum [NeZero M] (z : Paint n M P) (i : Fin n) (t : Shift n)
    (q : Fin P) (h : Same x y) : F z i x t q = F z i y t q := by
  have hh := close_sum z i t q le_rfl h
  simp only [mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

def fiber (A : V n M → Prop) (x : V n M) := {y | A y ∧ Same x y}

def pick (S : Set (V n M)) : V n M :=
  if h : S.Nonempty then h.choose else 0

theorem pick_mem {A : V n M → Prop} (h : A x) : A (pick (fiber A x)) ∧
    Same x (pick (fiber A x)) := by
  have hs : (fiber A x).Nonempty := ⟨x,h,Same.refl x⟩
  rw [pick,dite_eq_left hs]
  exact hs.choose_spec

theorem pick_identical (A : V n M → Prop) (h : Same x y) :
    pick (fiber A x) = pick (fiber A y) := by
  apply congrArg pick
  ext z
  exact ⟨fun hz => ⟨hz.1,h.symm.trans hz.2⟩,fun hz => ⟨hz.1,h.trans hz.2⟩⟩

end Katznelson.FiniteRotation.Table
end
