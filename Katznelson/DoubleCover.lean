module
public import Katznelson.DoublePalette
public import Katznelson.DoubleLift

@[expose] public section
noncomputable section
namespace Katznelson.Double
open Paper Set

variable {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (U : Set X)

/-- The first eight positions sample four consecutive base positions. -/
theorem covered
    (h : ∀ x, ∃ i : Fin 4, action T (i.val:ℤ) x ∈ U) :
    (⋃ i : Fin 8, (lift T : X × Bool → X × Bool)^[i.val] ⁻¹' (U ×ˢ {false})) = univ := by
  apply eq_univ_of_forall
  rintro ⟨x,b⟩
  cases b
  · obtain ⟨i,hi⟩ := h x
    apply mem_iUnion.mpr
    refine ⟨⟨2*i.val,by have := i.isLt; omega⟩,?_⟩
    change (lift T : X × Bool → X × Bool)^[2*i.val] (x,false) ∈ (U ×ˢ {false})
    rw [← at_nat,Nat.cast_mul,Nat.cast_ofNat,even]
    exact ⟨hi,rfl⟩
  obtain ⟨i,hi⟩ := h (T x)
  apply mem_iUnion.mpr
  refine ⟨⟨2*i.val+1,by have := i.isLt; omega⟩,?_⟩
  change (lift T : X × Bool → X × Bool)^[2*i.val+1] (x,true) ∈ (U ×ˢ {false})
  rw [← at_nat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    System.add,at_one,from_high,even]
  exact ⟨hi,rfl⟩

theorem avoids {R : Set ℕ} (h : missed T R U) :
    missed (lift T) (distances R) (U ×ˢ {false}) := by
  intro r hr
  apply eq_empty_of_forall_notMem
  rintro ⟨x,b⟩ ⟨⟨hx,hb⟩,ht⟩
  change b = false at hb
  subst b
  rw [mem_preimage,← at_nat] at ht
  rcases hr with ⟨d,hd,rfl⟩|ho
  · change action (lift T) ((2*d:ℕ):ℤ) (x,false) ∈ (U ×ˢ {false}) at ht
    rw [Nat.cast_mul,Nat.cast_ofNat,even,at_nat] at ht
    have hh : x ∈ U ∩ (T : X → X)^[d] ⁻¹' U := ⟨hx,ht.1⟩
    rw [h d hd] at hh
    exact hh
  change r%2 ≠ 0 at ho
  rw [show (r:ℤ) = 1+2*((r:ℤ)/2) by omega,System.add,at_one,even,from_low] at ht
  exact Bool.false_ne_true (Eq.symm ht.2)

end Katznelson.Double
end
