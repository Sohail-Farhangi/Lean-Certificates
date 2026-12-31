module

public import PCoeff.EdgeJump

/-! # Scaling the suspension and transporting displacement -/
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


theorem value_scale (p : Rows (Fin k)) (x z v : Fin k → ℝ) (s a : ℝ) :
    value p x (a • z) v s = a * value p x z v s := by
  simp only [value,weight,tally,Suspend.up,dn,position_smul,mul_neg,← mul_assoc,mul_add,mul_sum]

theorem transport_jump (h : Walk p l q) (hp : p.Valid) (x v : Fin k → ℝ) :
    p.jump (product ℝ l *ᵥ x) ⬝ᵥ (product ℝ l *ᵥ v) = q.jump x ⬝ᵥ v := by
  have hh := height_walk h hp x
  rw [height_jump,height_jump,neg_vecMul,neg_inj] at hh
  rw [hh,dotProduct_mulVec]

theorem transport_area (h : Walk p l q) (hp : p.Valid) (x z : Fin k → ℝ) :
    height p z ⬝ᵥ (product ℝ l *ᵥ x) = height q (undo l z) ⬝ᵥ x := by
  rw [undo_height h hp,dotProduct_mulVec]

end Edge

end PMix.Fixed
