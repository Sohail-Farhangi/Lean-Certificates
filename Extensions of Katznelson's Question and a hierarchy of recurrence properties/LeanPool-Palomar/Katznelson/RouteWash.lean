module
public import Katznelson.RouteScan
public import Katznelson.RouteRate

/-! Uniform read-lag condition for the actual addresses. Outside the cuts the comparison is exact, and the changing digit increases by one. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

theorem equal_marks {u v : Digits} (i : ℕ) (hx : u.x = v.x) (hd : u.d = v.d)
    (hw : ∀ t, u.w t = v.w t + if t = i then 1 else 0)
    (he : Carry.lowTag (V i) 1 (broad i) (v.w i+1) = Carry.lowTag (V i) 1 (broad i) (v.w i)) :
    stamps P A F.deck n u = stamps P A F.deck n v := by
  refine sum_congr rfl fun t _ => ?_
  rw [ink,ink,hx,hd,hw]
  by_cases ht : t = i
  · subst t; rw [ite_eq_left rfl,he]
  rw [ite_eq_right ht,add_zero]

theorem no_shift {u v : Digits} (hx : u.x = v.x) (hd : u.d = v.d) :
    tops h u = tops h v ∧ F.masks h n u = F.masks h n v := by
  constructor
  · funext t; rw [tops,tops,current,current,hx]
  simp only [current,masks,pour,hx,hd]

theorem clean (a : ℤ) {i : ℕ} (hi : i < n)
    (hv : (F.deck.digits A a).w i + 1 < V i)
    (he : Carry.lowTag (V i) 1 (broad i) ((F.deck.digits A a).w i + 1) =
      Carry.lowTag (V i) 1 (broad i) ((F.deck.digits A a).w i)) :
    Limit.Clean (F.canvas P h n) a (a+F.deck.D A i) i 1 := by
  obtain ⟨hx,hd,hw⟩ := F.deck.scanned A i a hv
  obtain ⟨h₁,h₂⟩ := F.no_shift h n hx hd
  refine ⟨hi,F.cut_eq P n (fun t _ => congrFun hd t),?_,?_,?_,
    F.equal_marks P n i hx hd hw he,fun t _ => hw t⟩ <;>
    simp only [canvas,view,scene,h₁,h₂]

open Filter

def scan : Limit.Scans (F.print P h) (archive P h (F.deck.D A)) (F.deck.D A) where
  M := fun _ => 1
  lo := fun _ => 1
  hi := fun i => broad i
  rare := by simpa using Deck.rare
  one _ := by simp
  free := by
    intro i
    filter_upwards [eventually_gt_atTop i] with k hk
    intro a
    dsimp only
    intro hv he
    exact ⟨rfl,F.clean P h k a hk hv he⟩

end Layout

end Katznelson.Routing
end
