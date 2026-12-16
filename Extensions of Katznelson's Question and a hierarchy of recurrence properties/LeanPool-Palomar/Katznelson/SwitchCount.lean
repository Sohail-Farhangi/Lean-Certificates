module
public import Katznelson.SwitchPush

/-! A pointwise counting inequality pulls back along a projection with a right translation lift, without any independence assumptions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] {N : ℕ}

def Saving (N : ℕ) (P : X → Prop) :=
  ∀ C : Finset X, (∀ x ∈ C, P x) → C.card*N ≤ Fintype.card X

theorem Saving.pull [AddCommGroup X] [AddCommGroup Y] {P : Y → Prop}
    (h : Saving N P) (f : X → Y) (s : Y → X) (hs : ∀ x y, f (x+s y) = f x + y) :
    Saving N (fun x => P (f x)) := by
  intro C hc
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply shift_bound C s
  intro x D hd
  have hh := h (D.map (Equiv.addLeft (f x)).toEmbedding) (by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    change P (f x + b)
    rw [← hs]
    exact hc _ (hd b hb))
  rw [card_map] at hh
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hh _

theorem Saving.project {B : ℕ} {p : Fin B → ℕ} [∀ j, NeZero (p j)]
    {b : Fin B} {P : ZMod (p b) → Prop} (h : Saving N P) :
    Saving N (fun x : Ringlets p => P (x b)) :=
  h.pull (fun x : Ringlets p => x b) (fun v => Pi.single b v) (fun _ _ => by simp)

theorem Saving.fst [AddCommGroup X] [AddCommGroup Y] {P : X → Prop}
    (h : Saving N P) : Saving N (fun x : X × Y => P x.1) :=
  h.pull Prod.fst (fun x => (x,0)) (fun _ _ => rfl)

end Katznelson.Switches
end
