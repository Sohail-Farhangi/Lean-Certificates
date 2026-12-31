module

public import PCoeff.EdgeLoss

/-! # Uniform cost of insisting on one label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


def internal (p : Rows (Fin k)) (x z v : Fin k → ℝ) (s : ℝ) :=
  ∑ i, height p z i * share (good p x v s) (inset p.top x i s)

theorem sandwich (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (v : Fin k → ℝ) (s : ℝ) :
    internal p x z v s ≤ value p x z v s ∧
    value p x z v s ≤ internal p x z v s + total p z * |s| := by
  unfold internal value weight tally
  rw [total_eq,sum_mul,← sum_add_distrib,← sum_add_distrib]
  let G := good p x v s
  constructor
  · refine sum_le_sum fun i _ ↦ ?_
    rw [height_eq,add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (inset_bound _ _ _ _ _).1 (hz.1 i)) ?_
    rw [internal_share hp hx]
    exact mul_le_mul_of_nonneg_left (inset_bound _ _ _ _ _).1 (hz.2 i)
  refine sum_le_sum fun i _ ↦ ?_
  have ht := mul_le_mul_of_nonneg_left (inset_bound G i p.top x s).2 (hz.1 i)
  have hb := mul_le_mul_of_nonneg_left (inset_bound G i p.bottom x s).2 (hz.2 i)
  refine (add_le_add ht hb).trans_eq ?_
  have he : share G (inset p.top x i s) = share G (inset p.bottom x i s) :=
    internal_share hp hx i
  change _ = height p z i * share G _ + height p z i * |s|
  rw [← he,height_eq]
  ring

end Edge

end PMix.Fixed
