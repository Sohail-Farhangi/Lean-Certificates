module

public import PMix.ZipUnwrap
public import PMix.Increments
public import PMix.RauzyNormalized

/-! # Slicing a recoded rectangle into its original levels -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


omit [NeZero n] in
theorem word_height (l : List (Arrow (Fin (n+1)))) (r : Fin (n+1) → ℝ)
    (i : Fin (n+1)) : spanLen (itinerary l i) r = (r ᵥ* product ℝ l) i := by
  rw [spanLen,sum_visits]
  simp only [itinerary_visits,cast_product]
  rfl

theorem slice {α : Type*} (r : α → ℝ) (v : List α) {t : ℝ}
    (ht : t ∈ Ico 0 (spanLen v r)) : ∃ k, ∃ hk : k < v.length,
      t - spanLen (v.take k) r ∈ Ico 0 (r v[k]) := by
  induction v generalizing t with
  | nil => simp [spanLen] at ht
  | cons i v ih =>
    by_cases h : t < r i
    · exact ⟨0,by simp,by simpa [spanLen] using (show t ∈ Ico 0 (r i) from ⟨ht.1,h⟩)⟩
    have he : spanLen (i::v) r = r i + spanLen v r := by simp [spanLen]
    obtain ⟨k,hk,hs⟩ := ih (t := t-r i) ⟨sub_nonneg.mpr (le_of_not_gt h),
      by linarith [ht.2]⟩
    exact ⟨k+1,by simpa using hk,by simpa [spanLen,sub_sub] using hs⟩

end Return
end PMix.Zip
