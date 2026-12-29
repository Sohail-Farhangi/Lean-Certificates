module
public import Covers.Adapt

/-! Robust exclusion on a separated pair. -/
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

theorem robust_pair {ε : ℝ} (A : Accuracy P ε) (ha : a.Correct P) (hd : d.Correct P)
    (h : Pair a d) (ht : x.Same y) (hc : y.c =ᶠ[atTop] x.c)
    (hn : ∀ t, if t ≤ a.l then a.Near (P t) t (x.c t) (y.c t) (A.δ t)
      else d.Near (P t) t (x.c t) (y.c t) (A.δ t)) :
    dist y.view.1 (quarter * x.view.1) < ε ∨
      dist y.view.2 (quarter * x.view.2) < ε := by
  obtain ⟨z,he,hf,hr⟩ := robust A (fun t => Tests a d (P t) t (x.c t)) ht
    (by
      filter_upwards [hc,eventually_gt_atTop a.l,eventually_gt_atTop d.l] with t e hl hk
      rw [Tests,ite_eq_right hl.not_ge,e]
      exact Fits.outside _ (fun hh => hk.not_ge hh.2)) (by
      intro t
      have ht := hn t
      by_cases hh : t ≤ a.l
      · simpa only [Tests,hh,ite_true,Near] using ht
      simpa only [Tests,hh,ite_false,Near] using ht)
  rw [Prod.dist_eq] at hr
  rcases separate ha hd h he hf with g|g
  · rw [g] at hr
    exact Or.inl (max_lt_iff.mp hr).1
  rw [g] at hr
  exact Or.inr (max_lt_iff.mp hr).2

end Interval

end Katznelson.Stages
end
