module
public import Katznelson.ListIncoming

/-! Both terminal quaternion channels of the integer coloring agree exactly with the circuit before rounding. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable {s : Prior A t} {x : Hand t} (hs : R.Seated h d s x)

include hs
theorem color_C (a : Bool) :
    C (R.part P b d A) (R.face P h b d) a =
    (table t).machine (lower P h b s) (R.upper P h) x (a,true) := by
  let f := cell (R.part P b d A) (R.face P h b d) a
  have hp : chain t f = chain t ((lower P h b s).c a) :=
    chain_eq _ _ (fun _ hi => R.cell_low P h b d hs.masks a hi)
  have ht : after t R.n f = after t R.n (cell (R.K P A) (R.H P h) a) :=
    after_eq _ _ (fun i hi _ => R.cell_after P h b d a i hi)
  have hc : f t = (if (R.K P A).ρ t = a then (R.H P h).P t else 1) *
      (table t).pick x (.inl (a,true)) := by
    rw [← hs.C a]
    unfold f cell
    rw [R.P_high P h b d le_rfl]
    simp only [part,cut,R.at_pivot,K]
    rfl
  change chain R.n f = _
  rw [chop f R.above,hp,ht,hc]
  rfl

theorem color_G (a : Bool) :
    G (R.part P b d A) (R.face P h b d) a =
    (table t).machine (lower P h b s) (R.upper P h) x (a,false) := by
  let f := row (R.part P b d A) (R.face P h b d) a
  have hp : chain t f = chain t ((table t).line (lower P h b s) (R.upper P h) x a) :=
    chain_eq _ _ (R.line_eq P h b d hs a)
  have ht : after t R.n f = after t R.n (row (R.K P A) (R.H P h) a) :=
    after_eq _ _ (fun i hi _ => R.row_after P h b d a i hi)
  have hg : f t = chain (q t) (W (R.K P A) (R.H P h) a t) *
      (table t).pick x (.inl (a,false)) := by
    rw [← hs.G a]
    unfold f row
    rw [funext (R.W_high P h b d a le_rfl)]
    simp only [part,cut,R.at_pivot]
  change chain R.n f = _
  rw [chop f R.above,hp,ht,hg]
  rfl

end Roof

end Katznelson.Refresh
end
