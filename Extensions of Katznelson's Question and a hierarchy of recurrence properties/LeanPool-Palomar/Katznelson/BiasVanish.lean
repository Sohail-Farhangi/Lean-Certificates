module
public import Katznelson.BiasWord

/-! Any term with an index occurring only once has zero average, by translating that sample alone. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {k : ℕ}

def Alone (u : Slots k → I) (j : Slots k) := ∀ i, u i = u j → i = j

theorem cancels [DecidableEq I] {ψ : Dual G} (hp : ψ ≠ 0) {u : Slots k → I}
    {j : Slots k} (hj : Alone u j) :
    ∑ z : I → G, word ψ u z = 0 := by
  classical
  obtain ⟨x,hx⟩ := not_forall.mp (mt AddChar.eq_zero_iff.mpr hp)
  let v : I → G := Pi.single (u j) (way j.1 x)
  have hv : word ψ u v = ψ x := by
    unfold word
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp only [v,Pi.single_eq_same]
      cases h : j.1 <;> simp [way]
    intro i _ hi
    have hn : u i ≠ u j := fun h => hi (hj i h)
    simp [v,Pi.single_eq_of_ne hn,way]
  have hs : (∑ z, word ψ u z)*ψ x = ∑ z, word ψ u z := by
    rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight v) _ _ (fun z => by
      change word ψ u z * ψ x = word ψ u (z+v)
      rw [word_add,hv])
  exact (mul_eq_zero.mp (show (∑ z, word ψ u z)*(ψ x - 1) = 0 by
    rw [mul_sub,hs,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hx)

end Katznelson.Channels
end
