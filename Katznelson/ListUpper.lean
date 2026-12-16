module
public import Katznelson.ListLast

/-! The rotations which are paired between two roofs. They refer only to the roofs, even for the nonlinear gate channels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def upper : Upper t where
  u
    | .inl s => if s.2 then
        (if (R.K P A).ρ t = s.1 then (R.H P h).P t else 1)
      else chain (q t) (W (R.K P A) (R.H P h) s.1 t)
    | .inr (a,w) => R.crown P h a w.1 w.2
  v
    | .inl s => if s.2 then after t R.n (cell (R.K P A) (R.H P h) s.1)
      else after t R.n (row (R.K P A) (R.H P h) s.1)
    | .inr _ => 1

theorem ahead (a : Bool) (i j : ℕ) :
    tailWalk (t-i) (R.n-i) ((R.face P h b d).gate a i j) ((R.part P b d A).h a i j) 1 =
      tailWalk (t-i) (R.n-i) ((R.H P h).gate a i j) ((R.K P A).h a i j) 1 := by
  apply tail_eq
  · exact fun k hk _ => R.gate_high P h b d a i j k (by omega)
  exact fun k hk _ => R.h_after P b d a i j k (by omega)

end Roof

end Katznelson.Refresh
end
