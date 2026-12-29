module
public import Covers.Separation

/-! Local ideal comparisons can be chosen first, then implemented on the common invariant tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks} {x y : Strip P k}
namespace Interval
variable {a d : Interval}
open Eleven.Charts (quarter)

def Near (a : Interval) (p : S) (t : ℕ) (c d : Raw) (δ : ℝ) :=
  ∃ w, a.Fits p t c w ∧ dist d w < δ

theorem idle {p : S} {c : Raw} {t : ℕ} {δ : ℝ} (h : ¬a.within t) (hd : 0 < δ) :
    a.Near p t c c δ :=
  ⟨c, Fits.outside a h, by simpa using hd⟩

variable {ε : ℝ}

theorem robust (A : Accuracy P ε) (F : ℕ → Raw → Prop) (ht : x.Same y)
    (hc : ∀ᶠ t in atTop, F t (y.c t))
    (hd : ∀ t, ∃ w, F t w ∧ dist (y.c t) w < A.δ t) :
    ∃ z : Strip P k, x.Same z ∧ (∀ t, F t (z.c t)) ∧ dist y.view z.view < ε := by
  classical
  choose w hw hw' using hd
  let c (t : ℕ) := if F t (y.c t) then y.c t else w t
  have hh : c =ᶠ[atTop] y.c := hc.mono fun _ h => ite_eq_left h
  obtain ⟨z,hz,he⟩ := y.replace c hh
  have hem : x.Same z := (Filter.EventuallyEq.trans
    (show z.z =ᶠ[atTop] y.z from hz) ht)
  refine ⟨z,hem,fun t => ?_,A.result y z hz ?_⟩
  · rw [he]
    dsimp [c]; split
    · assumption
    exact hw t
  intro t
  rw [he]
  dsimp [c]; split
  · rw [dist_self]; exact A.pos t
  exact hw' t

theorem robust_zero (A : Accuracy P ε) (ha : a.Correct P) (hz : a.bit = false)
    (ht : x.Same y) (hc : y.c =ᶠ[atTop] x.c)
    (hd : ∀ t, a.Near (P t) t (x.c t) (y.c t) (A.δ t)) :
    dist y.view.1 (quarter * x.view.1) < ε ∨ dist y.view.2 x.view.2 < ε := by
  obtain ⟨z,he,hf,hr⟩ := robust A (fun t => a.Fits (P t) t (x.c t)) ht
    (by
      filter_upwards [hc,eventually_gt_atTop a.l] with t h hl
      rw [h]
      exact Fits.outside _ (fun hh => hl.not_ge hh.2)) hd
  rw [Prod.dist_eq] at hr
  rcases alone ha hz he hf with g|g
  · exact Or.inl (g ▸ (max_lt_iff.mp hr).1)
  exact Or.inr (g ▸ (max_lt_iff.mp hr).2)

end Interval

end Katznelson.Stages
end
