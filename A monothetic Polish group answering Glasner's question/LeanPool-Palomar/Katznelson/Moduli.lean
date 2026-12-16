module
public import Katznelson.Primes
public import Katznelson.Meter
public import Mathlib.Data.Nat.ChineseRemainder

/-! Rows use two primes per axis. The third set of axes lies in
the auxiliary factor and will carry the meter. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Place (n M : ℕ) := (Fin M × Fin n × Bool) ⊕ Fin n

structure Moduli (n M : ℕ) where
  p : Place n M → ℕ
  inj : Function.Injective p
  spec : ∀ i, (p i).Prime ∧ M^2 < p i ∧ p i ≤ M^6

namespace Moduli
variable {n M : ℕ} (A : Moduli n M)

theorem exists_moduli (hM : 6 ≤ M) (hn : 3*n ≤ M) : Nonempty (Moduli n M) := by
  have hp : Fintype.card (Place n M) ≤ M^2 := by
    simp only [Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left M hn]
  obtain ⟨p,hq,hs⟩ := fresh_primes hM hp
  exact ⟨p,hq,hs⟩

instance nz (i : Place n M) : NeZero (A.p i) := ⟨(A.spec i).1.ne_zero⟩
instance nt (i : Place n M) : Nontrivial (ZMod (A.p i)) := by
  have : Fact (1 < A.p i) := ⟨(A.spec i).1.one_lt⟩
  infer_instance

abbrev D (l : Fin M) := ∀ i : Fin n × Bool, ZMod (A.p (.inl (l,i)))
abbrev V := ∀ l, A.D l
abbrev W := ∀ i : Fin n, ZMod (A.p (.inr i))

theorem cheap (l : Fin M) : Fintype.card (A.D l) ≤ M^(12*n) := by
  unfold D
  rw [Fintype.card_pi]
  apply (prod_le_prod (g := fun _ => M^6) (fun i _ => by
    rw [ZMod.card]; exact (A.spec _).2.2)).trans
  rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    ← pow_mul]
  exact le_of_eq (by ring_nf)

theorem cyclic : IsAddCyclic (A.V × A.W) := by
  refine ⟨(fun _ _ => 1,fun _ => 1),fun x => ?_⟩
  let z : ∀ i, ZMod (A.p i)
    | .inl (l,i) => x.1 l i
    | .inr i => x.2 i
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset (fun i => (z i).val) A.p univ
    (fun i _ => (A.spec i).1.ne_zero) (fun i _ j _ h =>
      (Nat.coprime_primes (A.spec i).1 (A.spec j).1).mpr (A.inj.ne h))
  have h (i : Place n M) : (k:ZMod (A.p i)) = z i :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk i (mem_univ _))).trans
      (ZMod.natCast_zmod_val _)
  refine ⟨k,Prod.ext (funext fun l => funext fun i => ?_) (funext fun i => ?_)⟩
  · change (k:ℤ) • (1 : ZMod (A.p (.inl (l,i)))) = z (.inl (l,i))
    simpa using h (.inl (l,i))
  change (k:ℤ) • (1 : ZMod (A.p (.inr i))) = z (.inr i)
  simpa using h (.inr i)

theorem big [NeZero n] : 2 ≤ Nat.card (A.V × A.W) := Finite.one_lt_card

end Moduli

end Katznelson.FiniteRotation
end
