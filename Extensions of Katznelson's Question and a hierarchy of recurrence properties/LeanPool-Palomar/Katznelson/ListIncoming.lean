module
public import Katznelson.ListUpper

/-! Identification of every earlier row of the integer coloring with a row of the finite lower circuit. Covers dummy channels as well. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

structure Seated (s : Prior A t) (x : Hand t) : Prop where
  masks : ((layout A).noise t d).earlier = s - R.shadow h
  H : ((layout A).noise t d).h = unitH x
  C : ∀ a, ((layout A).noise t d).c a = (table t).pick x (.inl (a,true))
  G : ∀ a, ((layout A).noise t d).g a = (table t).pick x (.inl (a,false))

variable {s : Prior A t} {x : Hand t} (hs : R.Seated h d s x)

include hs in
theorem incoming (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    R.crown P h a i j * (R.part P b d A).h a i j (t-i) =
    (table t).feed (R.upper P h) x a i j := by
  have e : i+(t-i) = t := by omega
  have he : (R.part P b d A).h a i j (t-i) = unitH x a i j := by
    have hx (k : ℕ) (hk : k = t) :
        ((layout A).atDigit R.n (R.mix b d) k).h a i j = unitH x a i j := by
      subst k
      rw [R.at_pivot,hs.H]
    exact hx _ e
  rw [he,Mesh.feed,dite_eq_left hi,dite_eq_left hj,Mesh.marks,Pairing.twist]
  simp only [unitH,dite_eq_left hi,dite_eq_left hj,upper,mul_one]

include hs in
theorem early_eq (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    W (R.part P b d A) (R.face P h b d) a i j =
      (table t).early (lower P h b s) (R.upper P h) x a i j := by
  have ht := R.above
  have he : t-i < R.n-i := by omega
  unfold W
  change walk (R.n-i) _ _ _ = _
  rw [break_walk he,R.gate_high P h b d a i j (t-i) (by omega),R.ahead P h b d]
  unfold Mesh.early
  rw [← R.incoming P h b d hs a hi hj]
  exact walk_eq (fun k hk => R.gate_low P h b d hs.masks a i j k (by omega))
    (fun k hk => R.h_low P b d a i j k (by omega)) _

include hs in
theorem line_eq (a : Bool) (i : ℕ) (hi : i < t) :
    row (R.part P b d A) (R.face P h b d) a i =
      (table t).line (lower P h b s) (R.upper P h) x a i := by
  rw [row,Mesh.line,R.g_low P b d a hi]
  congr 1
  exact chain_eq _ _ (fun j hj => R.early_eq P h b d hs a hi hj)

end Roof

end Katznelson.Refresh
end
