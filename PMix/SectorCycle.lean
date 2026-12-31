module

public import PMix.SectorSwitch
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring

/-! # A single cycle in even reversal dimension -/
@[expose] public section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X : Type*} {n : ℕ} [NeZero n]

theorem two_cyclic (hn : Odd n) {f : X → X} {p : Fin n → X}
    (h : ∀ i, f (p i) = p (i+2)) : Cyclic (range p) f := by
  rintro S hs ⟨x,hx⟩ ht _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := hs hx
  have hh (m : ℕ) : p (i + Nat.cast m * 2) ∈ S := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← h]
      exact ht ih
  obtain ⟨k,hk⟩ := hn
  have he : ((Nat.cast (k+1) : Fin n) * 2) = 1 := by
    rw [← show (Nat.cast 2 : Fin n) = 2 by simp,← Nat.cast_mul,
      show (k+1)*2 = n+1 by omega,Nat.cast_add,Fin.natCast_self,Nat.cast_one,zero_add]
  let l := j-i
  simpa only [Nat.cast_mul,mul_assoc,he,mul_one,Fin.cast_val_eq_self,l,add_sub_cancel] using
    hh (l.val * (k+1))

end PMix.Sectors
