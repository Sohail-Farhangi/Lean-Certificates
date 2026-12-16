module
public import Katznelson.ListCode

/-! Only finitely many profile bits are required, since the question asked in any lower row is no later than that row. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def key (t : ℕ) (p : Profile) : Fin t → Bool := fun i => p i.val

theorem ask_before {i t : ℕ} (hi : i < t) : ask i < t := by
  exact (ask_le i).trans_lt hi

theorem first {K : Cut} {x : View} {i : ℕ} (hi : i < K.n) (h : x.bad i = true) :
    choice K x i = K.p i := by
  have hm : i ∈ hits K x i := in_hits.mpr ⟨hi,le_rfl,h⟩
  have hn : (hits K x i).Nonempty := ⟨_,hm⟩
  have he := le_antisymm (min'_le _ _ hm) (in_hits.mp (min'_mem _ hn)).2.1
  rw [choice,dite_eq_left hn,he]

theorem inherit_bits {K L : Cut} {x y : View} {t : ℕ} (hk : t ≤ K.n) (hl : t ≤ L.n)
    (hp : K.p = L.p) (hb : ∀ i < t, x.bad i = y.bad i)
    (he : key t (choice K x t) = key t (choice L y t)) {i : ℕ} (hi : i ≤ t) :
    key t (choice K x i) = key t (choice L y i) := by
  induction hi using Nat.decreasingInduction with
  | self => exact he
  | of_succ i hi ih =>
    cases h : x.bad i with
    | false => rw [choice_next h,choice_next ((hb i hi).symm.trans h),ih]
    | true => rw [first (hi.trans_le hk) h,first (hi.trans_le hl) ((hb i hi).symm.trans h),hp]

end Katznelson.Refresh
end
