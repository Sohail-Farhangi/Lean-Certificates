module
public import Katznelson.ListClip
public import Katznelson.RouteUpper

/-! The complete low digit vector only depends on the position within the aligned block. Upper translations are allowed to be negative. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def spanAt (A : Fleet) (t : ℕ) := V t * Q A t

theorem span_pos (A : Fleet) (t : ℕ) : 0 < spanAt A t := Nat.mul_pos (v_pos t) (q_pos _ _)

instance span_ne (A : Fleet) (t : ℕ) : NeZero (spanAt A t) := ⟨ne_of_gt (span_pos _ _)⟩
instance deck_ne (A : Fleet) (t : ℕ) : NeZero ((deck A).D A t) := ⟨ne_of_gt ((deck A).pos _ _)⟩
instance radix_ne (A : Fleet) (t : ℕ) : NeZero ((deck A).F t) := ⟨ne_of_gt ((deck A).positive _)⟩

theorem period {d v p : ℕ} (hd : 0 < d) (h : d*v ∣ p) (x y : ℤ) :
    raw d v (x + (p:ℤ)*y) = raw d v x := by
  obtain ⟨k,rfl⟩ := h
  rw [raw,raw,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,
    Int.add_mul_ediv_left _ _ (by omega),Int.add_mul_emod_self_left]

theorem digit_lower {i : ℕ} (hi : i < t) (j y : ℤ) :
    let z := (deck A).digits A (j + ((deck A).D A t:ℤ)*y)
    let b := (deck A).digits A j
    z.w i = b.w i ∧ z.x i = b.x i ∧ z.d i = b.d i := by
  have hh := (deck A).divides A (show i+1 ≤ t from hi)
  rw [Deck.next] at hh
  have ha := (deck A).pos A i
  have hb : 0 < (deck A).splitAt A i := Nat.mul_pos ha (v_pos i)
  have hc : 0 < (deck A).endAt A i := Nat.mul_pos hb (q_pos _ _)
  have hx := dvd_trans (dvd_mul_right _ _) hh
  have hw : (deck A).splitAt A i ∣ (deck A).D A t :=
    dvd_trans ((deck A).divisors A i).2.1 hx
  exact ⟨period ha hw j y,period hb hx j y,period hc hh j y⟩

end Katznelson.Refresh
end
