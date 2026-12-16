module
public import Katznelson.ListLow

/-! At the new row the h input is fixed at 1, so the incoming factors for both terminal slots are determined before any draw. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem W_high (a : Bool) {i : ℕ} (hi : t ≤ i) (j : ℕ) :
    W (R.part P b d A) (R.face P h b d) a i j = W (R.K P A) (R.H P h) a i j := by
  unfold W
  apply walk_eq
  · exact fun k _ => R.gate_high P h b d a i j k (by omega)
  intro k _
  by_cases hm : t < i+k
  · exact R.h_after P b d a i j k hm
  have he : i = t := by omega
  have hz : k = 0 := by omega
  subst i k
  simp only [part,K,cut,layout,atDigit,noiseAt,unitH,dite_eq_right hm]

theorem row_after (a : Bool) (i : ℕ) (hi : t < i) :
    row (R.part P b d A) (R.face P h b d) a i = row (R.K P A) (R.H P h) a i := by
  have hw := funext (R.W_high P h b d a hi.le)
  rw [row,row,hw,R.g_after P b d a hi]
  rfl

theorem cell_after (a : Bool) (i : ℕ) (hi : t < i) :
    cell (R.part P b d A) (R.face P h b d) a i = cell (R.K P A) (R.H P h) a i := by
  rw [cell,cell,R.c_after P b d a hi,R.P_high P h b d hi.le]
  rfl

def crown (a : Bool) (i j : ℕ) :=
  transform (t-i) ((R.H P h).gate a i j (t-i))
    (tailWalk (t-i) (R.n-i) ((R.H P h).gate a i j) ((R.K P A).h a i j) 1)

end Roof

end Katznelson.Refresh
end
