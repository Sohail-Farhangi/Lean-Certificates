module
public import Katznelson.MeetMass

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

/-- Coordinates on circles are given by arbitrary lifts. -/
def Aligned (p : ℕ) (x y δ : ℝ) : Prop :=
  ∃ t : ℤ, |x-y-t*p| ≤ δ

namespace Aligned
variable {p : ℕ} {x y z δ ε : ℝ}

theorem of_bound (h : |x-y| ≤ δ) : Aligned p x y δ := ⟨0,by simpa⟩

theorem self (h : 0 ≤ δ) : Aligned p x x δ := of_bound (by simpa)

theorem symm (h : Aligned p x y δ) : Aligned p y x δ := by
  obtain ⟨t,ht⟩ := h
  exact ⟨-t,by push_cast; rw [show y-x- -↑t*p = -(x-y-t*p) by ring,abs_neg]; exact ht⟩

theorem trans (h : Aligned p x y δ) (g : Aligned p y z ε) : Aligned p x z (δ+ε) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := g
  refine ⟨t+s,?_⟩
  rw [Int.cast_add,show x-z-(↑t+↑s)*p = (x-y-t*p)+(y-z-s*p) by ring]
  exact (abs_add_le _ _).trans (add_le_add ht hs)

theorem mono (h : Aligned p x y δ) (g : δ ≤ ε) : Aligned p x y ε := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,ht.trans g⟩

theorem add (h : Aligned p x y δ) (a : ℝ) : Aligned p (x+a) (y+a) δ := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by simpa only [add_sub_add_right_eq_sub]⟩

theorem periodic (t : ℤ) (k : ZMod p) :
    hat p (y+(t:ℝ)*p) k = hat p y k := by
  have hz : (((t*(p:ℤ)):ℤ):ZMod p) = 0 := by simp
  rw [show (t:ℝ)*p = (↑(t*(p:ℤ)):ℝ) by push_cast; rfl]
  simp only [hat,Int.floor_add_intCast,Int.fract_add_intCast,Int.cast_add,hz,add_zero]

theorem overlap [NeZero p] (h : Aligned p x y δ) :
    1-δ ≤ ∑ a : ZMod p, min (hat p x a) (hat p y a) := by
  obtain ⟨t,ht⟩ := h
  rw [sub_sub] at ht
  have hu := meet_mass (p := p) x (y+(t:ℝ)*p)
  simp only [periodic] at hu
  exact (sub_le_sub_left ht _).trans hu

end Aligned

end Katznelson.FiniteRotation.Table
end
