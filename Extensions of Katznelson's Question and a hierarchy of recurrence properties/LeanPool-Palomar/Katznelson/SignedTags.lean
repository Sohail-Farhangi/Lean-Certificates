module
public import Katznelson.RouteColor

/-! Lemma 16.1 for records and differences with the actual truncated carry tags used in Lemma 17.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal


open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}
  (F : Layout A) (h : Ready A) {n : ℕ}

/-- Equality of the actual truncated tags rules out every carry on
this tape. Unintended positions are part of the list. -/
theorem direct_on (u : Lineup P A) (a d : ℤ)
    (hk : Keys ((u.tape F.deck n).filterMap Place.key))
    (he : displacement (u.tape F.deck n) = d)
    (ht : (F.canvas P h n).carry (a+d) = (F.canvas P h n).carry a) :
    Direct (u.tape F.deck n) a := by
  apply carry_test _ hk
  rw [he,u.labels,u.labels]
  exact ht

theorem signed_record (r : Hop P A) (b : Bool) (hr : r.l < n) (a : ℤ)
    (ht : (F.canvas P h n).carry (a+Hop.signed b (r.record h (F.deck.D A)).d) =
      (F.canvas P h n).carry a) :
    Direct ((r.line h b).tape F.deck n) a :=
  direct_on F h _ _ _ (.inl ⟨r.a,List.perm_iff_count.mpr (r.tally h b F.deck hr)⟩)
    (r.integral h b F.deck hr) ht

theorem separated_records (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a)
    (hs : s.l < n) (a : ℤ)
    (ht : (F.canvas P h n).carry (a+((r.record h (F.deck.D A)).d -
      (s.record h (F.deck.D A)).d)) = (F.canvas P h n).carry a) :
    Direct ((r.both h s).tape F.deck n) a :=
  direct_on F h _ _ _ (r.ordered h s e ha F.deck hs)
    (r.difference h s e F.deck hs) ht


/-- The two endpoints are oriented by the signed displacement before
applying Direct. If this displacement is negative, the proof starts at
the larger endpoint. This covers the absolute value used in R. -/
theorem absolute_records (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a)
    (hs : s.l < n) (a : ℤ) :
    let d := (r.record h (F.deck.D A)).d - (s.record h (F.deck.D A)).d
    let b := a + (d.natAbs : ℤ)
    (F.canvas P h n).carry b = (F.canvas P h n).carry a →
      (b = a + d ∧ Direct ((r.both h s).tape F.deck n) a) ∨
      (a = b + d ∧ Direct ((r.both h s).tape F.deck n) b) := by
  intro d b ht
  rcases le_total 0 d with hd|hd
  · have hb : b = a + d := by unfold b; rw [Int.natCast_natAbs,abs_of_nonneg hd]
    exact .inl ⟨hb,separated_records F h r s e ha hs a (by rw [hb] at ht; exact ht)⟩
  have hb : a = b + d := by
    unfold b
    rw [Int.natCast_natAbs,abs_of_nonpos hd]
    ring
  refine .inr ⟨hb,separated_records F h r s e ha hs b ?_⟩
  change (F.canvas P h n).carry (b+d) = _
  rw [← hb,ht]

end Katznelson.Routing
end
