module
public import Katznelson.ListAddress

/-! Reading a single pair of ordinary digits in all the blocks belonging to one roof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

theorem ordinary (a : ℤ) (k : Fin (spanAt A t)) (d : ℤ) {j : ℤ} (hj : Inside A t j) :
    let z := (deck A).digits A (site a k d j)
    let b := (deck A).digits A (site a k 0 0)
    z.w t = b.w t ∧ z.x t = b.x t := by
  have hp := (deck A).pos A t
  have hs : 0 < (deck A).splitAt A t := Nat.mul_pos hp (v_pos _)
  have hw : (deck A).D A t * V t ∣ (deck A).endAt A t :=
    ((deck A).divisors A t).2.1
  have hx : (deck A).splitAt A t * Q A t ∣ (deck A).endAt A t := dvd_refl _
  have hk : (j+((deck A).D A t:ℤ)*k.val) / ((deck A).D A t:ℤ) =
      (0+((deck A).D A t:ℤ)*k.val) / ((deck A).D A t:ℤ) := by
    rw [Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt hj.1 hj.2,
      Int.add_mul_ediv_left _ _ (by positivity),Int.zero_ediv]
  simp only [Deck.digits,site,period hp hw,period hs hx]
  exact ⟨Deck.same hk (dvd_refl _),Deck.same hk ((deck A).divisors A t).1⟩

theorem site_low (a : ℤ) (k : Fin (spanAt A t)) (d j : ℤ) {i : ℕ} (hi : i < t) :
    let z := (deck A).digits A (site a k d j)
    let b := (deck A).digits A j
    z.w i = b.w i ∧ z.x i = b.x i ∧ z.d i = b.d i := by
  simp only [site,end_eq,Nat.cast_mul,mul_assoc,add_assoc,← mul_add]
  exact digit_lower hi _ _

end Katznelson.Refresh
end
