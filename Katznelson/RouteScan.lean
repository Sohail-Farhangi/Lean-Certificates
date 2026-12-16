module
public import Katznelson.RouteLag

/-! A scan moves exactly one low digit, leaving the entire structural and randomizing streams fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem lower_frozen {i t : ℕ} (ht : t < i) (a : ℤ) :
    (E.digits A (a+E.D A i)).w t = (E.digits A a).w t ∧
    (E.digits A (a+E.D A i)).x t = (E.digits A a).x t ∧
    (E.digits A (a+E.D A i)).d t = (E.digits A a).d t := by
  obtain ⟨_,hb,hc⟩ := E.divisors A t
  have hd := hc.trans (E.divides A ht)
  have h₁ : 0 < E.splitAt A t := Nat.mul_pos (E.pos A t) (v_pos t)
  have h₂ : 0 < E.endAt A t := Nat.mul_pos h₁ (q_pos A t)
  refine ⟨Deck.periodic (E.pos A t) (hb.trans hd) a,Deck.periodic h₁ hd a,Deck.periodic h₂ ?_ a⟩
  rw [← E.next]
  exact E.divides A ht

theorem scanned (i : ℕ) (a : ℤ) (hv : (E.digits A a).w i + 1 < V i) :
    let u := E.digits A (a+E.D A i)
    let v := E.digits A a
    u.x = v.x ∧ u.d = v.d ∧ ∀ t, u.w t = v.w t + if t = i then 1 else 0 := by
  obtain ⟨ha,hb⟩ := E.raise A i a hv
  have hw {t : ℕ} (ht : i < t) : E.splitAt A i ∣ E.D A t :=
    ((E.divisors A i).2.1.trans (E.divisors A i).2.2).trans (E.divides A ht)
  have hx {t : ℕ} (ht : i ≤ t) : E.splitAt A i ∣ E.splitAt A t := by
    rcases ht.eq_or_lt with rfl|h
    · exact dvd_refl _
    exact (hw h).trans (E.divisors A t).1
  dsimp only
  refine ⟨funext fun t => ?_,funext fun t => ?_,fun t => ?_⟩
  · rcases lt_or_ge t i with ht|ht
    · exact (E.lower_frozen A ht a).2.1
    exact congrArg (fun z : ℤ => z%(Q A t : ℤ)) (higher (hx ht) hb)
  · rcases lt_or_ge t i with ht|ht
    · exact (E.lower_frozen A ht a).2.2
    exact congrArg (fun z : ℤ => z%(E.F t : ℤ)) (higher ((hx ht).trans (E.divisors A t).2.1) hb)
  rcases lt_trichotomy t i with ht|rfl|ht
  · simpa [ht.ne] using (E.lower_frozen A ht a).1
  · simpa using ha
  rw [ite_eq_right ht.ne',add_zero]
  exact congrArg (fun z : ℤ => z%(V t : ℤ)) (higher (hw ht) hb)

end Deck

end Katznelson.Routing
end
