module
public import Katznelson.GrayGrid
public import Mathlib.Data.Fintype.Option

/-! A reflected one-coordinate walk and a uniform enumeration with an explicit independent residue. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

def bend (a : Fin 22) : ZMod 11 × Bool :=
  if a.val < 11 then (a.val,false) else (((21-a.val:ℕ):ZMod 11),true)

theorem bend_injective : Function.Injective bend := by
  intro a b h
  have hv (u : Fin 22) :
      ((bend u).1.val = u.val ∧ (bend u).2 = false) ∨
      ((bend u).1.val = 21-u.val ∧ (bend u).2 = true) := by
    unfold bend
    split
    · exact .inl ⟨ZMod.val_natCast_of_lt (by omega),rfl⟩
    exact .inr ⟨ZMod.val_natCast_of_lt (by omega),rfl⟩
  have ha := hv a
  rw [h] at ha
  have hb := hv b
  exact Fin.ext (by rcases ha with ⟨_,ha⟩|⟨_,ha⟩ <;>
    rcases hb with ⟨_,hb⟩|⟨_,hb⟩ <;> first | omega | simp_all)

def fold : Fin 22 ≃ ZMod 11 × Bool :=
  Equiv.ofBijective bend ((Fintype.bijective_iff_injective_and_card bend).mpr
    ⟨bend_injective,by simp [ZMod.card]⟩)

theorem fold_ends {a b : Fin 22} (ha : a.val+1=22) (hb : b.val=0) :
    (fold a).1 = (fold b).1 := by
  have h₁ : a = 21 := Fin.ext (by change a.val=21; omega)
  have h₂ : b = 0 := Fin.ext hb
  rw [h₁,h₂]
  rfl

structure Order (I : Type) where
  n : ℕ
  pos : 0 < n
  R : Type
  [fin : Fintype R]
  [ne : Nonempty R]
  read : Fin n ≃ (I → ZMod 11) × R
  wrap : ∀ a b, a.val+1 = n → b.val = 0 → (read a).1 = (read b).1
  step : ∀ a b, a.val+1 = b.val → ∀ i j,
      (read a).1 i ≠ (read b).1 i → (read a).1 j ≠ (read b).1 j → i = j

attribute [instance] Order.fin Order.ne

end Katznelson.Gray
end
