module
public import Revision.GInverse

/-! An affine subset of the integers containing arbitrarily divisible elements contains zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Congruences
theorem affine {P : ℤ → Prop} (ha : ∀ a b c, P a → P b → P c → P (a-b+c))
    (hd : ∀ n : ℕ, 0 < n → ∃ b, P b ∧ (n:ℤ) ∣ b) : P 0 := by
  obtain ⟨a,ha',_⟩ := hd 1 (by decide)
  obtain ⟨b,hb,he⟩ := hd (a.natAbs+1) (Nat.zero_lt_succ _)
  by_cases hab : a = b
  · subst b
    have hz : a = 0 := by
      by_contra hn
      have := Int.natAbs_le_of_dvd_ne_zero he hn
      omega
    exact hz ▸ ha'
  let S : AddSubgroup ℤ :=
    { carrier := {x | P (x+a)}
      zero_mem' := by simpa using ha'
      add_mem' := by
        intro x y hx hy
        change P (x+a) at hx
        change P (y+a) at hy
        change P (x+y+a)
        rw [show x+y+a = x+a-a+(y+a) by omega]
        exact ha _ _ _ hx ha' hy
      neg_mem' := by
        intro x hx
        change P (x+a) at hx
        change P (-x+a)
        rw [show -x+a = a-(x+a)+a by omega]
        exact ha _ _ _ ha' hx ha' }
  have hmem : b-a ∈ S := show P (b-a+a) from by simpa using hb
  obtain ⟨c,hc,hcd⟩ := hd (b-a).natAbs (by omega)
  have hcd' : b-a ∣ c := by simpa using hcd
  obtain ⟨z,hz⟩ := hcd'
  have hs : c ∈ S := by
    rw [hz,mul_comm]
    simpa only [zsmul_eq_mul,Int.cast_id] using S.zsmul_mem hmem z
  have hn : P (-c+a) := S.neg_mem hs
  simpa using ha _ _ _ hn ha' hc

end Congruences

end RegisterAction

end Katznelson.Lifting
end
