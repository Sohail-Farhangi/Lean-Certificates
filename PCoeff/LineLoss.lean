module

public import PCoeff.LineControl

/-! # The unnormalized marked deficit and its two sums -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


def loss (p : Rows (Fin k)) (v x y : Fin k → ℝ) :=
  height p y ⬝ᵥ x - Edge.value p x y v (p.jump x ⬝ᵥ v)

theorem loss_eq (p : Rows (Fin k)) (v x y : Fin k → ℝ) :
    loss p v x y =
      ∑ i, (Suspend.up p y i * miss p v p.top i x + dn p y i * miss p v p.bottom i x) := by
  rw [loss,Edge.value,Edge.weight,tally,tally,← sum_add_distrib,dotProduct,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [height_eq,miss,miss,shareAt,shareAt]; ring

theorem top_fee (p : Rows (Fin k)) : p.top.length + 1 ≤ fee p := by unfold fee; omega
theorem bot_fee (p : Rows (Fin k)) : p.bottom.length + 1 ≤ fee p := by unfold fee; omega

theorem loss_scale (hp : Standard p) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (y : Fin k → ℝ) :
    loss p v (t • x) y = t * loss p v x y := by
  rw [loss_eq,loss_eq,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [miss_scale hp hx ht hn (top_fee p),miss_scale hp hx ht hn (bot_fee p)]
  ring

end Pencil

end PMix.Fixed
