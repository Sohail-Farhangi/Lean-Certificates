module
public import Katznelson.ListSite

/-! Quotients at the beginning and end of a randomizing digit, including for blocks preceding the origin. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def site (a : ℤ) (k : Fin (spanAt A t)) (d j : ℤ) : ℤ :=
  j + ((deck A).D A t:ℤ)*k.val + ((deck A).endAt A t:ℤ)*(d + ((deck A).F t:ℤ)*a)

def Inside (A : Fleet) (t : ℕ) (j : ℤ) :=
  0 ≤ j ∧ j < ((deck A).D A t:ℤ)

def Valid (A : Fleet) (t : ℕ) (d : ℤ) :=
  0 ≤ d ∧ d < ((deck A).F t:ℤ)

theorem end_eq (A : Fleet) (t : ℕ) :
    (deck A).endAt A t = (deck A).D A t * spanAt A t := by
  rw [Deck.endAt,Deck.splitAt,spanAt,mul_assoc]

theorem first_q (a : ℤ) (k : Fin (spanAt A t)) (d : ℤ) {j : ℤ} (hj : Inside A t j) :
    site a k d j / ((deck A).endAt A t:ℤ) = d + ((deck A).F t:ℤ)*a := by
  have hp := (deck A).pos A t
  have hb := span_pos A t
  rw [site,end_eq,Nat.cast_mul,Int.add_mul_ediv_left _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (add_nonneg hj.1 (by positivity)) ?_,zero_add]
  have hk : (k.val:ℤ)+1 ≤ spanAt A t := by omega
  nlinarith [hj.2]

theorem last_q (a : ℤ) (k : Fin (spanAt A t)) {d j : ℤ} (hj : Inside A t j)
    (hd : Valid A t d) : site a k d j / ((deck A).D A (t+1):ℤ) = a := by
  have hp := (deck A).positive t
  rw [Deck.next,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (by positivity),first_q a k d hj,
    Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt hd.1 hd.2,zero_add]

theorem read_d (a : ℤ) (k : Fin (spanAt A t)) {d j : ℤ} (hj : Inside A t j)
    (hd : Valid A t d) : ((deck A).digits A (site a k d j)).d t = d := by
  change raw _ _ _ = _
  rw [raw,first_q a k d hj,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hd.1 hd.2]

end Katznelson.Refresh
end
