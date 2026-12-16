module
public import Katznelson.ListBits

/-! A common finite profile header guarantees common choices below the cut, including every bit used for the additive code. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Shift A t) (x : Hand t) (e : Extra)

def loaded := R.part P b (R.index P h s x e) A
def seen := R.face P h b (R.index P h s x e)
def result (i : ℕ) := choice (R.loaded P h b s x e) (R.seen P h b s x e) i
def headline := key t (R.response P h t)

variable (Y : Roof t) (y : Hand t) (eh : R.headline P h = Y.headline P h)

include eh in
theorem common {i : ℕ} (hi : i ≤ t) :
    key t (R.result P h b s x e i) = key t (Y.result P h b s y e i) := by
  unfold result
  refine inherit_bits (K:=R.loaded P h b s x e) (L:=Y.loaded P h b s y e) R.above.le Y.above.le rfl ?_ ?_ hi
  · intro j hj
    exact (R.bad_low P h b _ (R.seated P h s x e).masks hj).trans
      (Y.bad_low P h b _ (Y.seated P h s y e).masks hj).symm
  unfold loaded seen
  rw [R.response_high P h b _ le_rfl,Y.response_high P h b _ le_rfl]
  exact eh

include eh in
theorem value_eq {i : ℕ} (hi : i < t) :
    value (R.loaded P h b s x e) (R.seen P h b s x e) i =
    value (Y.loaded P h b s y e) (Y.seen P h b s y e) i := by
  exact congrArg Reading.unit (congrFun (R.common P h b s x e Y y eh hi.le)
    ⟨_,ask_before hi⟩)

end Roof

end Katznelson.Refresh
end
