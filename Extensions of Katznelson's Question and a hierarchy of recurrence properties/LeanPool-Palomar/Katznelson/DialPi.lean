module
public import Katznelson.SwitchWide

/-! One cyclic generator for a finite family of coprime cyclic registers, with natural representatives available for integer routing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Dials
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem natural (g x : G) (h : x ∈ AddSubgroup.zmultiples g) :
    ∃ n : ℕ, n < Nat.card G ∧ n • g = x := by
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hn := Nat.card_pos (α:=G)
  have hp : 0 < (Nat.card G:ℤ) := by positivity
  have h₁ := Int.emod_nonneg z hp.ne'
  have h₂ := Int.emod_lt_of_pos z hp
  exact ⟨(z%(Nat.card G:ℤ)).toNat,by omega,by
    rw [← natCast_zsmul,Int.toNat_of_nonneg h₁,mod_natCard_zsmul]⟩

theorem cyclic_pi {I : Type} [Fintype I] {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
    (hy : ∀ i, IsAddCyclic (Y i))
    (hp : ∀ i j, i ≠ j → Nat.Coprime (Nat.card (Y i)) (Nat.card (Y j))) :
    IsAddCyclic (∀ i, Y i) := by
  classical
  choose g hg using fun i => IsAddCyclic.exists_generator (α:=Y i)
  refine ⟨g,fun x => ?_⟩
  choose n hn using fun i => natural (g i) (x i) (hg i _)
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset n (fun i => Nat.card (Y i)) univ
    (fun i _ => Nat.card_pos.ne') (fun i _ j _ h => hp i j h)
  refine ⟨k,funext fun i => ?_⟩
  have he : k % Nat.card (Y i) = n i % Nat.card (Y i) := hk i (mem_univ _)
  change (k:ℤ) • g i = x i
  rw [natCast_zsmul,← mod_natCard_nsmul,he,mod_natCard_nsmul]
  exact (hn i).2

theorem prime_cycles {I : Type} [Fintype I] {p : I → ℕ} [∀ i, NeZero (p i)]
    (h : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    IsAddCyclic (∀ i, ZMod (p i)) := by
  apply cyclic_pi (fun _ => inferInstance)
  intro i j he
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,ZMod.card]
  exact (Nat.coprime_primes (hp i) (hp j)).mpr (h.ne he)

end Katznelson.Dials
end
