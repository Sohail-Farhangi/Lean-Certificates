module
public import Katznelson.CarryOne

/-! Signed mixed radix arithmetic. The fee is paid only if a unit enters the current digit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

def displacement : List Place → ℤ
  | [] => 0
  | d::l => d.c + d.q * displacement l

def total : List Place → ℤ → Tags
  | [],_ => 0
  | d::l,a => d.f (a % d.q) + total l (a / d.q)

def Direct : List Place → ℤ → Prop
  | [],_ => True
  | d::l,a => (a+displacement (d::l))%d.q = a%d.q + d.c ∧
    (a+displacement (d::l))/d.q = a/d.q + displacement l ∧ Direct l (a/d.q)

theorem Place.move (d : Place) (l : List Place) (a : ℤ) (i : UnitCarry) :
    (a + displacement (d::l) + i.val)%d.q = (d.jump a i).v ∧
    (a + displacement (d::l) + i.val)/d.q =
      a/d.q + displacement l + (d.jump a i).carry := by
  have he : a + displacement (d::l) + i.val = a+(d.c+i.val)+d.q*displacement l := by
    rw [displacement]
    ring
  rw [he, Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ d.pos.ne']
  constructor
  · rfl
  unfold jump
  dsimp
  ring

theorem Place.direct (d : Place) (l : List Place) (a : ℤ)
    (h : (d.jump a clear).carry = 0) (e : Direct l (a/d.q)) : Direct (d::l) a := by
  obtain ⟨h₁,h₂⟩ := d.move l a clear
  rw [h,add_zero] at h₂
  have he := (d.jump a clear).straight h
  simp only [clear,add_zero] at h₁ h₂
  refine ⟨?_,h₂,e⟩
  rw [h₁,← sub_eq_iff_eq_add']
  simpa only [Place.jump,clear,add_zero] using he

def fee (i : UnitCarry) : ℕ := if i.val = 0 then 0 else 1
theorem fee_le (i : UnitCarry) : fee i ≤ 1 := by unfold fee; split <;> decide

theorem idle_cost (d : Place) (a : ℤ) (i : UnitCarry) (h : d.key = none) (z : Zone) :
    (ink (d.f (d.jump a i).v z - d.f (d.jump a i).u z)).card + fee (d.jump a i).out ≤
      fee i := by
  obtain ⟨hw,hs⟩ := d.quiet (d.jump a i) rfl (by
    simpa only [Place.jump,d.idle h,zero_add] using i.property)
  by_cases hi : i.val = 0
  · simp [fee,Jump.out,Place.jump,d.idle h,hi,ink]
  rw [show fee i = 1 by simp [fee,hi]]
  by_cases he : (d.jump a i).carry = 0
  · simpa only [fee,Jump.out,he,ite_true,add_zero] using hs z
  simp [hw he,ink,fee,Jump.out,he]


theorem account (l : List Place) (a : ℤ) (i : UnitCarry) :
    ∃ (t : List Pulse) (s : Tags), t.map Pulse.key = l.filterMap Place.key ∧
      (∀ z, (ink (s z)).card ≤ t.length + fee i) ∧
      total l (a+displacement l+i.val) - total l a = taps t + s ∧
      (Stopped t → i = clear → Direct l a) := by
  induction l generalizing a i with
  | nil => exact ⟨[],0,rfl,by simp [ink],by simp [total,taps],fun _ _ => trivial⟩
  | cons d l ih =>
    obtain ⟨t,s,hk,hs,ht,hb⟩ := ih (a/d.q) (d.jump a i).out
    have E : total (d::l) (a+displacement (d::l)+i.val) - total (d::l) a =
        (d.f (d.jump a i).v - d.f (d.jump a i).u) + (taps t + s) := by
      rw [total,total,(d.move l a i).1,(d.move l a i).2,← ht]
      change _ - _ = (d.f _ - d.f (a % d.q)) +
        (total l (a / d.q + displacement l + (d.jump a i).carry) - _)
      abel
    cases h : d.key with
    | none =>
      refine ⟨t,d.f (d.jump a i).v - d.f (d.jump a i).u + s,
        by simp [h,hk],?_,by rw [E]; abel,?_⟩
      · intro z
        rw [Pi.add_apply,Pi.sub_apply]
        have := idle_cost d a i h z
        exact (ink_triangle _ _).trans (by have := hs z; omega)
      intro stopped hi
      subst i
      have he : (d.jump a clear).carry = 0 := by simp [Place.jump,clear,d.idle h]
      exact d.direct l a he (hb stopped (Subtype.ext he))
    | some z =>
      refine ⟨d.pulse a i z h::t,s,by simp [h,hk,Place.pulse],?_,?_,?_⟩
      · intro j
        have := fee_le (d.jump a i).out
        rw [List.length_cons]
        exact (hs j).trans (by omega)
      · rw [E]
        simp only [taps,List.map_cons,List.sum_cons,Place.pulse,add_assoc]
      intro stopped hi
      subst i
      have he : (d.jump a clear).carry = 0 := stopped _ (List.mem_cons_self ..)
      apply d.direct l _ he
      exact hb (fun x hx => stopped x (List.mem_cons_of_mem _ hx)) (Subtype.ext he)

/-- Lemma 10.1. The entries of the list are ordered from least
significant to most significant. Unintended places are included. -/
theorem carry_test (l : List Place) (h : Keys (l.filterMap Place.key))
    (a : ℤ) (e : total l (a+displacement l) = total l a) : Direct l a := by
  obtain ⟨t,s,hk,hs,ht,hb⟩ := account l a clear
  rw [← hk] at h
  have he : taps t+s = 0 := by
    rw [← ht]
    simp only [clear,add_zero,e,sub_self]
  apply hb _ rfl
  apply stopped h _ _ he
  intro z
  have hl : t.length ≤ 4 := by simpa using h.length
  exact (hs z).trans (show t.length + fee clear ≤ 4 by
    simpa [fee,clear] using hl)

end Katznelson.Carry
end
