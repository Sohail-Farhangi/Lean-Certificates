module
public import Katznelson.RouteSingle
public import Katznelson.RouteDuet

/-! The abstract address test is now discharged for every single record, at every integer, once the cutoff passes its endpoint. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

open Carry

variable (F : Layout A) (h : Ready A) {n : ℕ}

theorem addressed (u : Lineup P A) (R : Set Record) (f : ℕ → ZMod 5) (a s : ℤ)
    (hk : Keys ((u.tape F.deck n).filterMap Place.key))
    (he : displacement (u.tape F.deck n) = s)
    (hy : ∀ x y : Digits, (∀ t < n, y.x t = x.x t + (u t).x.c) →
      (∀ t < n, y.d t = x.d t) →
      ∃ v, Comparison (F.cut P n x) R (F.view P h n x) v (F.view P h n y))
    (hw : ∀ t, ((u t).w.c : ZMod 5) = f t) :
    (F.canvas P h n).Addressed a (a+s) R f := by
  have ha : a+s = a + displacement (u.tape F.deck n) := by rw [he]
  refine ⟨_,hk,ha,(u.labels F.deck n _).symm,(u.labels F.deck n _).symm,fun hd => ?_⟩
  have ht := u.exact_digits F.deck ha hd
  have hm := fun t ht' => (ht t ht').2.2
  refine ⟨F.cut_eq P n hm,hy _ _ (fun t ht' => (ht t ht').2.1) hm,?_⟩
  intro t ht'
  change ((F.deck.digits A (a+s)).w t : ZMod 5) - ((F.deck.digits A a).w t : ZMod 5) = f t
  rw [(ht t ht').1,Int.cast_add,add_sub_cancel_left,hw]

theorem address (r : Hop P A) (hr : r.l < n) (a : ℤ) :
    (F.canvas P h n).Addressed a (a+(r.record h (F.deck.D A)).d)
      {r.record h (F.deck.D A)} (spike r.i) := by
  apply addressed F h (r.line h false)
  · exact .inl ⟨r.a,List.perm_iff_count.mpr (r.tally h false F.deck hr)⟩
  · exact r.integral h false F.deck hr
  · intro x y hx hd
    refine solo F h _ r hr (fun t ht => ?_) hd
    rw [hx _ ht,Hop.xc]
    rfl
  intro t
  rw [Hop.wc]
  exact balance r t

theorem paired (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a) (hs : s.l < n) (a : ℤ) :
    (F.canvas P h n).Addressed a
      (a+((r.record h (F.deck.D A)).d - (s.record h (F.deck.D A)).d))
      {r.record h (F.deck.D A),s.record h (F.deck.D A)} (fun t => spike r.i t - spike s.i t) := by
  apply addressed F h (r.both h s)
  · exact r.ordered h s e ha F.deck hs
  · exact r.difference h s e F.deck hs
  · intro x y hx hd
    refine duet F h _ r s e ha hs (fun t ht => ?_) hd
    rw [hx _ ht,Hop.both_x _ _ _ e]
  intro t
  rw [Hop.both_w _ _ _ e,Int.cast_sub,balance,balance]

end Katznelson.Routing
end
