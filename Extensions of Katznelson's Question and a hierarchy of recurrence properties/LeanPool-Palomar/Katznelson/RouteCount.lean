module
public import Katznelson.RouteRole

/-! The cardinal bound for the simultaneous finite list. Later high vertices have already been selected; every active mask is in a strictly earlier batch. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

theorem many {I : Type} [DecidableEq I] [Fintype I] (F : I → Type)
    [∀ i, Fintype (F i)] {u t : ℕ} (hu : 0 < u) (hi : Fintype.card I ≤ t)
    (h : ∀ i, Fintype.card (F i) ≤ u) : Fintype.card (∀ i, F i) ≤ u^t := by
  rw [Fintype.card_pi]
  apply (prod_le_pow_card _ _ u (fun i _ => h i)).trans
  rw [card_univ]
  exact Nat.pow_le_pow_right hu hi

theorem Frame.mask_bound {t : ℕ} (A : Frame t) (j : Slot t) :
    Fintype.card (A.C.Y j) ≤ A.budget := by
  have h := Fintype.card_le_of_injective
    (fun z : A.C.Y j => ((0:A.C.X), (Pi.single j z : A.C.MasksAt))) (by
      intro x y he
      simpa using congrFun (congrArg Prod.snd he) j)
  apply h.trans
  exact (Nat.card_eq_fintype_card (α:=A.C.X × A.C.MasksAt)).symm.le.trans (le_max_right _ _)

variable {S : Set Profile} (P : Plan S) (A : Fleet) {n m t u : ℕ}

abbrev Highs (A : Fleet) (m n : ℕ) (i : Fin m) := (A (start n+i.val)).C.X
abbrev Lows (P : Plan S) (A : Fleet) (m n : ℕ) (i : Fin m) := Label P A n i.val

theorem labels (hm : m ≤ n) (ht : start n ≤ t) (hu : 2 ≤ u)
    (hh : ∀ s, s < start n → (A s).budget ≤ u) :
    Fintype.card (Tuple (Lows P A m n)) ≤ (u*u^t)^t := by
  have hn := reach n
  apply many (Lows P A m n) (by positivity) (by rw [Fintype.card_fin]; omega)
  intro j
  change Fintype.card (ZMod (q j.val) × ∀ w, Factor P A n j.val w) ≤ _
  rw [Fintype.card_prod,ZMod.card]
  apply Nat.mul_le_mul
  · exact (le_max_left _ _).trans (hh j.val (by omega))
  apply many (Factor P A n j.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact ht)
  intro w
  exact ((A w.val.val).mask_bound _).trans (hh _ w.val.isLt)

theorem later (hm : m ≤ n) (j : Fin m) (hu : 2 ≤ u)
    (hh : ∀ s, rev s < rev (start n+j.val) → (A s).budget ≤ u) :
    Fintype.card (Later (Highs A m n) j) ≤ u^(start n+j.val) := by
  apply many (fun k : {k : Fin m // j < k} => Highs A m n k.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; have := reach n; omega)
  intro k
  exact (A _).high_bound.trans (hh _ (earlier k.property (by omega)))

theorem enough (h : Ready A) (hm : m ≤ n) (j : Fin m) :
    High (A (start n+j.val)).C.G
      (2^(m^3 * Fintype.card (Tuple (Lows P A m n)) *
        Fintype.card (Later (Highs A m n) j))) := by
  obtain ⟨u,hu,hh,_,hk⟩ := h (start n+j.val)
  apply (A _).C.graph.any
  rw [Fintype.card_fin]
  apply le_trans _ hk
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul _ (later A hm j hu hh)
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by have := reach n; omega) _)
  apply labels P A hm (by omega) hu
  intro s hs
  apply hh
  rw [at_rev (show j.val ≤ n by omega)]
  exact (prior hs).trans_le (Nat.le_add_right _ _)

end Katznelson.Routing
end
