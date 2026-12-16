module
public import Katznelson.CarryInk

/-! The input to a jump includes the incoming unit. Carry −1 and carry +1 are both handled. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

structure Jump where
  q : ℤ
  u : ℤ
  v : ℤ
  e : ℤ
  carry : ℤ
  ux : 0 ≤ u
  uy : u < q
  vx : 0 ≤ v
  vy : v < q
  add : v + carry*q = u+e
  size : 100*|e| < q

namespace Jump
variable (x : Jump)

def delta (C : ℤ) : Gauge := paint x.q C x.v - paint x.q C x.u
theorem options : x.carry = -1 ∨ x.carry = 0 ∨ x.carry = 1 := by
  have hx := x.add
  have hs := x.size
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  by_contra! h
  rcases (show x.carry ≤ -2 ∨ 2 ≤ x.carry by omega) with w|w
  · have := mul_le_mul_of_nonneg_right w (show 0 ≤ x.q by omega)
    omega
  have := mul_le_mul_of_nonneg_right w (show 0 ≤ x.q by omega)
  omega

theorem straight (h : x.carry = 0) : x.v - x.u = x.e := by
  have := x.add
  rw [h,zero_mul,add_zero] at this
  omega

theorem wrap_small {C : ℤ} (hc : 0 < C) (h : |x.e| ≤ C) (w : x.carry ≠ 0) :
    x.delta C = 0 := by
  funext i
  have hw := (widths hc.le i).1
  have eq := x.add
  have h₁ := x.ux
  have h₂ := x.uy
  have h₃ := x.vx
  have h₄ := x.vy
  rw [abs_le] at h
  have he : strip x.q C x.u i ∧ strip x.q C x.v i := by
    unfold strip
    rcases x.options with r|r|r <;> rw [r] at eq <;> simp only [neg_mul,one_mul,zero_mul] at eq <;> omega
  simp [delta,paint,he.1,he.2]

theorem small_jump {C : ℤ} (hc : 0 < C) (hq : 1000*C ≤ x.q) (h : |x.e| ≤ C) :
    (ink (x.delta C)).card ≤ 1 := by
  by_cases hn : x.carry = 0
  · exact small hc hq (by rw [x.straight hn]; exact h)
  simp [x.wrap_small hc h hn,ink]

theorem broad {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q) (hp : 20*C < |x.e|)
    (h : (ink (x.delta C)).card < 10) : x.carry = 0 := by
  by_contra hw
  refine h.ne (ink_all fun i => ?_)
  have hi := x.add
  have hz := x.size
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have he : x.e = |x.e| ∨ x.e = -|x.e| := by
    rcases le_total 0 x.e with u|u
    · exact Or.inl (abs_of_nonneg u).symm
    rw [abs_of_nonpos u,neg_neg]
    exact Or.inr rfl
  obtain ⟨hw₁,hw₂⟩ := widths hc.le i
  obtain ⟨hi₁,hi₂⟩ := cuts (by omega : 100 ≤ x.q) i
  rcases x.options with r|r|r <;> rw [r] at hi <;>
    simp only [neg_mul,one_mul,zero_mul] at hi
  all_goals
    unfold delta
    rw [Pi.sub_apply,sub_ne_zero]
    unfold paint strip
    split_ifs <;> first | decide | omega


theorem clean {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q) (hp : 20*C < |x.e|)
    (h : (ink (x.delta C)).card < 10) :
    C ≤ x.u ∧ x.u < x.q-C ∧ C ≤ x.v ∧ x.v < x.q-C := by
  have hw := x.straight (x.broad hc hs hp h)
  have hz := x.size
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have he : x.e = |x.e| ∨ x.e = -|x.e| := by
    rcases le_total 0 x.e with u|u
    · exact Or.inl (abs_of_nonneg u).symm
    rw [abs_of_nonpos u,neg_neg]
    exact Or.inr rfl
  by_contra! bad
  refine h.ne (ink_all fun i => ?_)
  obtain ⟨hw₁,hw₂⟩ := widths hc.le i
  unfold delta
  rw [Pi.sub_apply,sub_ne_zero]
  intro e
  have he' := (paint_zero x.q C x.v i).symm.trans
    ((show paint x.q C x.v i = 0 ↔ paint x.q C x.u i = 0 by rw [e]).trans
      (paint_zero x.q C x.u i))
  unfold strip at he'
  omega

end Jump

end Katznelson.Carry
end
