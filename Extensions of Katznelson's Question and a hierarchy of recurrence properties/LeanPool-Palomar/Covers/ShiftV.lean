module
public import Covers.Change

/-! Passing a prescribed power to a weighted coordinate with zero reset. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {t : ℕ} {p : S} {x y : Ribbon S} {s : Settings}

theorem V_change {a b : ℤ} {v : Site} (lo hi : ℤ)
    (hp : y.prob = x.prob) (hd : y.lane v = R (order (t+1)) a (x.lane v))
    (he : b = a + spark t p v hi) (hr : b = 0 ∨ reset p v s = 0) :
    V t p (change t lo hi s) y v = R (common t) b (V t p s x v) := by
  have hr' : reset p v (change t lo hi s) = R (before t) b (reset p v s) := by
    have hr₀ : reset p v (change t lo hi s) = reset p v s := rfl
    rw [hr₀]
    rcases hr with h|h
    · rw [h,zero_R]
    rw [h,R_zero]
  rw [V,Y_change t s lo hi a v hp hd,pole_change,hr']
  have ht := cross_turn (before t) a (spark t p v hi) (Y t s x v) (pole t p v s)
  rw [← he] at ht
  rw [ht]
  exact merge_turn _ _ _ _

theorem bank_turn {s' : Settings} {v : Site} {a : ℤ}
    (h : V t p s' y v = R (common t) a (V t p s x v)) :
    (bank t p s' y).lane v = R (order t) a ((bank t p s x).lane v) := by
  change pad _ (pad _ (V t p s' y v)) = R _ _ (pad _ (pad _ (V t p s x v)))
  rw [h,pad_turn,pad_turn]

end Katznelson.Answer
end
