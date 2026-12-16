module
public import Katznelson.ListTrim
public import Katznelson.RouteInterval

/-! Ordinary averages along integer intervals, reorganized into full consecutive subintervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def chunk (d : ℕ) (f : ℤ → ℝ) (a : ℤ) := block d f a / d

theorem e_chunk (d : ℕ) (f : ℤ → ℝ) (a : ℤ) :
    chunk d f a = E (fun i : Fin d => f (i.val+a)) := by
  unfold chunk block E
  rw [Fintype.card_fin,← Fin.sum_univ_eq_sum_range]

theorem subblocks (l m : ℕ) (f : ℤ → ℝ) (a : ℤ) :
    chunk (l*m) f a = E (fun j : Fin l => chunk m f (j.val*m+a)) := by
  unfold chunk E
  rw [tile,Fintype.card_fin,← Fin.sum_univ_eq_sum_range,← sum_div,Nat.cast_mul]
  ring

theorem level (A : Fleet) (t : ℕ) :
    (deck A).D A (t+1) = (deck A).F t * (spanAt A t * (deck A).D A t) := by
  rw [Deck.next,end_eq]; ring

end Katznelson.Refresh
end
