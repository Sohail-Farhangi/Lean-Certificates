module
public import Katznelson.ListProfile

/-! Once the incoming mask vector is prescribed, all data needed by the common lower circuit are literally equal, not merely close. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Prior A t)

def lowView := scene P A b.w (tops h b) (maskIn h b s)

def lower : Lower where
  gate := (lowView P h b s).gate
  h := ((layout A).cut P t b).h
  c := cell ((layout A).cut P t b) (lowView P h b s)
  g := ((layout A).cut P t b).g

theorem low_digit {i : ℕ} (hi : i < t) :
    (layout A).atDigit R.n (R.mix b d) i = (layout A).atDigit t b i := by
  rw [atDigit,atDigit,ite_eq_left (hi.trans R.above),ite_eq_left hi,(R.low b d hi).2.2]

theorem top_low {i : ℕ} (hi : i < t) : tops h (R.mix b d) i = tops h b i := by
  simp only [tops,current,(R.low b d hi).2.1]

variable {s} (hs : ((layout A).noise t d).earlier = s - R.shadow h)

include hs in
theorem bad_low {i : ℕ} (hi : i < t) :
    (R.face P h b d).bad i = (lowView P h b s).bad i := by
  simp only [face,view,scene,lowView,R.top_low h b d hi,R.mask_before h b d hs hi]

include hs in
theorem gate_low (a : Bool) (i j k : ℕ) (hi : i+k < t) :
    (R.face P h b d).gate a i j k = (lower P h b s).gate a i j k := by
  simp only [face,view,scene,lower,lowView,R.top_low h b d hi,R.mask_before h b d hs hi]

include hs in
theorem cell_low (a : Bool) {i : ℕ} (hi : i < t) :
    cell (R.part P b d A) (R.face P h b d) a i = (lower P h b s).c a i := by
  simp only [cell,part,cut,face,view,scene,lower,lowView,R.top_low h b d hi,
    R.mask_before h b d hs hi,R.low_digit (A:=A) b d hi]

theorem h_low (a : Bool) (i j k : ℕ) (hi : i+k < t) :
    (R.part P b d A).h a i j k = ((layout A).cut P t b).h a i j k := by
  simp only [part,cut,R.low_digit (A:=A) b d hi]

theorem g_low (a : Bool) {i : ℕ} (hi : i < t) :
    (R.part P b d A).g a i = ((layout A).cut P t b).g a i := by
  simp only [part,cut,R.low_digit (A:=A) b d hi]

end Roof

end Katznelson.Refresh
end
