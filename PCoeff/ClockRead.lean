module

public import PCoeff.ClockOffset
public import PCoeff.RowPreserves

/-! # Reading a word of induced labels on the original clock -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


def follows (r : Rows (Fin k)) (x : Fin k → ℝ) :
    List (Fin k) → ℝ → ℝ → Prop
  | [], s, t => s = t
  | j::w, s, t => s ∈ piece r.top x j ∧ follows r x w (r.iet x s) t

theorem follows.lift (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hf : follows r x w a b) : (p.iet y)^[time l w] a = b := by
  induction w generalizing a with
  | nil => exact hf
  | cons j w ih =>
    rw [follows] at hf
    rw [time,List.map_cons,List.sum_cons,add_comm,Function.iterate_add_apply,
      (h.tower hp hw hf.1).1.2.2.1]
    exact ih hf.2

theorem follows.near (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hf : follows r x w a b) (ha : a ∈ piece r.top x i) (hb : b ∈ piece r.top x i)
    {m : ℕ} (hm : m < (itinerary l i).length) (ht : x i ≤ t) :
    (p.iet y)^[m] a ∈ nearSet (p.iet y) (time l w) t := by
  rw [nearSet,mem_ofPred_eq,Real.dist_eq,← Function.iterate_add_apply,
    add_comm,Function.iterate_add_apply,hf.lift h hp hw,h.shift hp hw ha hb hm.le]
  exact abs_sub_le_iff.mpr ⟨by linarith only [ha.1,hb.2,ht],by linarith only [ha.2,hb.1,ht]⟩

end Clock

end PMix.Fixed
