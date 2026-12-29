module
public import Covers.Supply
public import Covers.Links

/-! Exact size bound for the product of simultaneous restrictions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

variable {r : Specs}
variable {S : Set Profile} (P : Plan S) (A : Factory r) {n m t u : ℕ}

abbrev TopAt (A : Factory r) (m n : ℕ) (i : Fin m) := (A (start n+i.val)).C.X
abbrev BaseAt (P : Plan S) (A : Factory r) (m n : ℕ) (i : Fin m) := LabelAt P A n i.val

theorem cardBase (hm : m ≤ n) (ht : start n ≤ t) (hu : 2 ≤ u)
    (hh : ∀ s, s < start n → (A s).budget ≤ u) :
    Fintype.card (Tuple (BaseAt P A m n)) ≤ (u*u^t)^t := by
  have hn := reach n
  apply many (BaseAt P A m n) (by positivity) (by rw [Fintype.card_fin]; omega)
  intro j
  change Fintype.card (ZMod (q j.val) × ∀ w, Mask P A n j.val w) ≤ _
  rw [Fintype.card_prod,ZMod.card]
  apply Nat.mul_le_mul
  · exact (le_max_left _ _).trans (hh j.val (by omega))
  apply many (Mask P A n j.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact ht)
  intro w
  exact ((A w.val.val).mask_bound _).trans (hh _ w.val.isLt)

theorem cardTail (hm : m ≤ n) (j : Fin m) (hu : 2 ≤ u)
    (hh : ∀ s, rev s < rev (start n+j.val) → (A s).budget ≤ u) :
    Fintype.card (Later (TopAt A m n) j) ≤ u^(start n+j.val) := by
  apply many (fun k : {k : Fin m // j < k} => TopAt A m n k.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; have := reach n; omega)
  intro k
  exact (A _).high_bound.trans (hh _ (earlier k.property (by omega)))

theorem needed (h : Supplied A) (hm : m ≤ n) (j : Fin m) :
    High (A (start n+j.val)).C.G
      (2^(m^3 * Fintype.card (Tuple (BaseAt P A m n)) *
        Fintype.card (Later (TopAt A m n) j))) := by
  obtain ⟨u,hu,hh,_,hk⟩ := h (start n+j.val)
  apply (A _).C.graph.any
  rw [Fintype.card_fin]
  apply le_trans _ hk
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul _ (cardTail A hm j hu hh)
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by have := reach n; omega) _)
  apply cardBase P A hm (by omega) hu
  intro s hs
  apply hh
  rw [at_rev (show j.val ≤ n by omega)]
  exact (prior hs).trans_le (Nat.le_add_right _ _)


end Katznelson.Gears
end
