module
public import Katznelson.ListOffset

/-! High gate, trigger and multiplier data are independent of every low digit. At the pivot only the ordinary inputs remain fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def K (A : Fleet) := (layout A).cut P R.n R.z
def H := (layout A).view P h R.n R.z
def part (A : Fleet) := (layout A).cut P R.n (R.mix b d)
def face := (layout A).view P h R.n (R.mix b d)

theorem top_high {i : ℕ} (hi : t ≤ i) : tops h (R.mix b d) i = tops h R.z i := by
  simp only [tops,current,(R.high b d hi).2]

theorem bad_high {i : ℕ} (hi : t ≤ i) : (R.face P h b d).bad i = (R.H P h).bad i := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem P_high {i : ℕ} (hi : t ≤ i) : (R.face P h b d).P i = (R.H P h).P i := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem gate_high (a : Bool) (i j k : ℕ) (hi : t ≤ i+k) :
    (R.face P h b d).gate a i j k = (R.H P h).gate a i j k := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem noise_high {i : ℕ} (hi : t < i) :
    (layout A).atDigit R.n (R.mix b d) i = (layout A).atDigit R.n R.z i := by
  rw [atDigit,atDigit,R.beyond b d hi]

end Roof

end Katznelson.Refresh
end
