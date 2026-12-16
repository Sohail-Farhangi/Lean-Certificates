module
public import Katznelson.ListHead

/-! Exact matching of the whole additive code for all low residues. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Shift A t) (x : Hand t) (e : Extra) (Y : Roof t) (y : Hand t)
variable (eh : R.headline P h = Y.headline P h)

include eh in
theorem step_eq {i : ℕ} (hi : i < t) :
    step (R.loaded P h b s x e) (R.seen P h b s x e) i =
    step (Y.loaded P h b s y e) (Y.seen P h b s y e) i := by
  have hz : (R.loaded P h b s x e).z i = (Y.loaded P h b s y e).z i := by
    simp only [loaded,part,cut,R.low_digit (A:=A) b _ hi,Y.low_digit (A:=A) b _ hi]
  have hw : (R.seen P h b s x e).w i = (Y.seen P h b s y e).w i :=
    (R.low b (R.index P h s x e) hi).1.trans (Y.low b (Y.index P h s y e) hi).1.symm
  rw [step,step,hz,hw,R.value_eq P h b s x e Y y eh hi]

include eh in
theorem equal_code :
    tag (R.loaded P h b s x e) (R.seen P h b s x e) =
    tag (Y.loaded P h b s y e) (Y.seen P h b s y e) := by
  unfold loaded seen
  rw [R.code_eq P h b s x e,Y.code_eq P h b s y e]
  exact congrArg (· + s.2.1) (sum_congr rfl fun i hi =>
    R.step_eq P h b s x e Y y eh (mem_range.mp hi))

end Roof

end Katznelson.Refresh
end
