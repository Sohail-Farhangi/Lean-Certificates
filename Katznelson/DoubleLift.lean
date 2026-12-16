module
public import Katznelson.Literal

@[expose] public section
noncomputable section
namespace Katznelson.Double
open Paper Set

variable {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)

def lift : (X × Bool) ≃ₜ (X × Bool) where
  toFun p := (if p.2 then T p.1 else p.1, !p.2)
  invFun p := (if p.2 then p.1 else T.symm p.1, !p.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp
  continuous_toFun := by
    rw [continuous_prod_of_discrete_right]
    rintro (_|_)
    · exact continuous_id.prodMk continuous_const
    exact T.continuous.prodMk continuous_const
  continuous_invFun := by
    rw [continuous_prod_of_discrete_right]
    rintro (_|_)
    · exact T.symm.continuous.prodMk continuous_const
    exact continuous_id.prodMk continuous_const

@[simp] theorem from_low (x : X) : lift T (x,false) = (x,true) := rfl
@[simp] theorem from_high (x : X) : lift T (x,true) = (T x,false) := rfl

theorem two (x : X) (b : Bool) :
    action (lift T) 2 (x,b) = (T x,b) := by
  rw [show (2:ℤ) = 1+1 from rfl,System.add,at_one]
  cases b <;> rfl

theorem even (x : X) (b : Bool) (n : ℤ) :
    action (lift T) (2*n) (x,b) = (action T n x,b) := by
  induction n using Int.induction_on with
  | zero => simp [System.zero]
  | succ n ih =>
    rw [mul_add,mul_one,add_comm (2*_),System.add,ih,two,add_comm,System.add,at_one]
  | pred n ih =>
    have ht : Function.Injective (action (lift T) 2) :=
      ((action (lift T)).homeo 2).injective
    apply ht
    rw [← System.add,show 2 + 2*(-(n:ℤ)-1) = 2*(-(n:ℤ)) by ring,ih,two]
    rw [← at_one T,← System.add,show 1+(-(n:ℤ)-1) = -(n:ℤ) by ring]

theorem minimal (h : (action T).Minimal) : (action (lift T)).Minimal := by
  rintro ⟨x,b⟩ U hU ⟨⟨y,c⟩,hy⟩
  have hh : ∀ z : X, ∃ n : ℤ, (action (lift T)) (2*n) (z,c) ∈ U := by
    intro z
    obtain ⟨n,hn⟩ := h z ((fun u => (u,c)) ⁻¹' U)
      (hU.preimage (continuous_id.prodMk continuous_const)) ⟨y,hy⟩
    exact ⟨n,by rw [even]; exact hn⟩
  by_cases he : b = c
  · subst b
    obtain ⟨n,hn⟩ := hh x
    exact ⟨_,hn⟩
  obtain ⟨n,hn⟩ := hh (if b then T x else x)
  refine ⟨2*n+1,?_⟩
  rw [System.add,at_one]
  cases b <;> cases c <;> first | exact hn | contradiction

end Katznelson.Double
end
