module

public import PCoeff.LooseNorm

/-! # Bracketing heights while controlling the kernel coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


structure Bracket (p : Rows (Fin k)) (x y : Fin k → ℝ) (D L U : ℝ) : Prop where
  left : x ∈ cone p
  right : y ∈ cone p
  pos : 0 < total p y
  slack : 0 ≤ D
  low : Loose p (x-L • y) (D*total p y)
  high : Loose p (U • y-x) (D*total p y)

def Near (p : Rows (Fin k)) (x y : Fin k → ℝ) (η R : ℝ) :=
  ∃ D L U, Bracket p x y D L U ∧ η ≤ L ∧ D+2*(U-L) ≤ R

namespace Bracket
variable (h : Bracket p x y D L U)
include h

theorem lower : L * total p y ≤ total p x := by
  have hh := h.low.total_nn
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

theorem upper : total p x ≤ U * total p y := by
  have hh := h.high.total_nn
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

theorem le : L ≤ U := le_of_mul_le_mul_right (h.lower.trans h.upper) h.pos

theorem bound_low : total p (x-L • y) ≤ (U-L)*total p y := by
  rw [map_sub,map_smul,smul_eq_mul,sub_mul]
  exact sub_le_sub h.upper le_rfl

theorem bound_high : total p (U • y-x) ≤ (U-L)*total p y := by
  rw [map_sub,map_smul,smul_eq_mul,sub_mul]
  exact sub_le_sub le_rfl h.lower

end Bracket

end Suspend

end PMix.Fixed
