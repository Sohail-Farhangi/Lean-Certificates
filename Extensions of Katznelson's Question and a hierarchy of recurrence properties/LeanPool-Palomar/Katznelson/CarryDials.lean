module
public import Katznelson.CarryPair

/-! Step behavior for the low, structural and randomizing digits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Zone := Bool × Bool
abbrev Tags := Zone → Gauge

def Quiet (q : ℤ) (f : ℤ → Tags) : Prop :=
  ∀ x : Jump, x.q = q → |x.e| ≤ 1 →
    (x.carry ≠ 0 → f x.v = f x.u) ∧
    ∀ z, (ink (f x.v z - f x.u z)).card ≤ 1

def highTag (q : ℤ) (b : Bool) (u : ℤ) : Tags :=
  fun z => if z = (true,b) then paint q 2 u else 0

def lowTag (q lo hi : ℤ) (u : ℤ) : Tags :=
  fun z => if z.1 then 0 else paint q (if z.2 then hi else lo) u

theorem quiet_high {q : ℤ} (h : 2000 ≤ q) (b : Bool) : Quiet q (highTag q b) := by
  rintro x rfl e
  constructor
  · intro w
    have eq := sub_eq_zero.mp (x.wrap_small (C:=2) (by decide) (by omega) w)
    funext z
    simp only [highTag,eq]
  intro z
  unfold highTag
  split
  · exact x.small_jump (by decide) h (by omega)
  simp [ink]

theorem quiet_low {q lo hi : ℤ} (l : 0 < lo) (h : lo ≤ hi) (e : 1000*hi ≤ q) :
    Quiet q (lowTag q lo hi) := by
  rintro x rfl he
  constructor
  · intro w
    funext z
    unfold lowTag
    split
    · rfl
    apply sub_eq_zero.mp
    exact x.wrap_small (by split <;> omega) (by split <;> omega) w
  intro z
  unfold lowTag
  split
  · simp [ink]
  exact x.small_jump (by split <;> omega) (by split <;> omega) (by split <;> omega)

theorem quiet_extra {q : ℤ} {f : ℤ → Tags} (h : f (q-1) = f 0)
    (step : ∀ i : ℤ, 0 ≤ i → i+1 < q → ∀ z, (ink (f (i+1) z - f i z)).card ≤ 1) :
    Quiet q f := by
  rintro x rfl he
  have a := x.add
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  rw [abs_le] at he
  have hw : x.carry ≠ 0 → f x.v = f x.u := by
    intro w
    rcases x.options with r|r|r
    · rw [r,neg_mul,one_mul] at a
      rw [show x.u = 0 by omega,show x.v = x.q-1 by omega,h]
    · contradiction
    rw [r,one_mul] at a
    rw [show x.v = 0 by omega,show x.u = x.q-1 by omega,h]
  refine ⟨hw,fun z => ?_⟩
  by_cases hx : x.carry = 0
  · have b := x.straight hx
    rcases (show x.v = x.u ∨ x.v = x.u+1 ∨ x.u = x.v+1 by omega) with k|k|k
    · simp [k,ink]
    · rw [k]
      exact step _ x.ux (by omega) z
    rw [k,show ink (f x.v z - f (x.v+1) z) = ink (f (x.v+1) z - f x.v z) by
      ext; simp only [mem_ink,Pi.sub_apply,sub_ne_zero,ne_comm]]
    exact step _ x.vx (by omega) z
  simp [hw hx,ink]

end Katznelson.Carry
end
