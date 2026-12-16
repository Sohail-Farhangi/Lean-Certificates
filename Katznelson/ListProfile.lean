module
public import Katznelson.ListHigh

/-! The profile answer at the pivot and all later answers are fixed throughout the full randomizing list, even in the presence of a trigger at the pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def response (i : ℕ) := choice (R.K P A) (R.H P h) i

theorem response_high {i : ℕ} (hi : t ≤ i) :
    choice (R.part P b d A) (R.face P h b d) i = R.response P h i := by
  have he : hits (R.part P b d A) (R.face P h b d) i =
      hits (R.K P A) (R.H P h) i := by
    ext j
    rw [in_hits,in_hits]
    by_cases hj : i ≤ j
    · rw [R.bad_high P h b d (hi.trans hj)]
      rfl
    simp [hj]
  unfold response choice
  rw [he]
  rfl

theorem at_pivot :
    (layout A).atDigit R.n (R.mix b d) t = (layout A).noise t d := by
  rw [atDigit,ite_eq_left R.above,R.pivot]

theorem h_after (a : Bool) (i j k : ℕ) (hi : t < i+k) :
    (R.part P b d A).h a i j k = (R.K P A).h a i j k := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

theorem g_after (a : Bool) {i : ℕ} (hi : t < i) :
    (R.part P b d A).g a i = (R.K P A).g a i := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

theorem c_after (a : Bool) {i : ℕ} (hi : t < i) :
    (R.part P b d A).c a i = (R.K P A).c a i := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

end Roof

end Katznelson.Refresh
end
