module

public import PCoeff.LineMatrix
public import PCoeff.LineProduct
public import PCoeff.ConeBase

/-! # Change of the complete score relative to the level -/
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

variable {x' y' : Fin k → ℝ} {U R : ℝ}


def residual (p : Rows (Fin k)) (v : Fin k → ℝ) (U : ℝ) (x y : Fin k → ℝ) :=
  loss p v x y - U * (height p y ⬝ᵥ x)

theorem residual_eq (p : Rows (Fin k)) (v : Fin k → ℝ) (U : ℝ) (x y : Fin k → ℝ) :
    residual p v U x y =
      ∑ i, (Suspend.up p y i * excess p v U p.top i x + dn p y i * excess p v U p.bottom i x) := by
  rw [residual,loss_eq,dotProduct,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [excess,excess,height_eq]; ring

theorem residual_scale (hp : Standard p) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (U : ℝ) (y : Fin k → ℝ) :
    residual p v U (t • x) y = t * residual p v U x y := by
  rw [residual,residual,loss_scale hp hx ht hn,dotProduct_smul,smul_eq_mul]; ring

theorem residual_shift (hp : Standard p) (hx : ∀ i, 0 < x i) (hx' : ∀ i, 0 < x' i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hu : U ∈ Set.Ioo (0:ℝ) 1)
    (hi : ∀ i, x i ≤ R) (hy : y' ∈ baseSet p) (y : Fin k → ℝ) :
    residual p v U x' y' - residual p v U x y ≤
      k * (changeBound p N R x x' y y' + changeBound p N R x x' y y') := by
  rw [residual_eq,residual_eq,← sum_sub_distrib]
  have hh (i : Fin k) : height p y' i ≤ 1 := (height_le hy.1 i).trans_eq hy.2
  refine le_trans (sum_le_sum (g:=fun _ ↦ changeBound p N R x x' y y' + changeBound p N R x x' y y') fun i _ ↦ ?_) ?_
  · rw [add_sub_add_comm]
    exact add_le_add (term_shift hp hx hx' hn (top_fee p) hu i (hi i) (line_up p i)
      ⟨hy.1.1 i,(up_le hy.1 i).trans (hh i)⟩ y)
      (term_shift hp hx hx' hn (bot_fee p) hu i (hi i) (line_dn p i)
        ⟨hy.1.2 i,(dn_le hy.1 i).trans (hh i)⟩ y)
  simp [mul_add]

end Pencil

end PMix.Fixed
