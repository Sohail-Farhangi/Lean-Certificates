module

public import PCoeff.EdgeBreak

/-! # Return-time uniqueness modulo the absolute kernel at a broken seam -/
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


/-- Absolute, not relative: relations on the peripheral lattice are allowed. -/
def Separated (p : Rows (Fin k)) (z : Fin k → ℝ) :=
  ∀ u w : List (Fin k), cost z u = cost z w → same p u w

theorem discontinuous (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : Break p x i j)
    (hs : Separated p z) (ha : a ∈ Set.Ioc 0 (x i))
    (hu : follows p x w (position p.top x j-a) (position p.bottom x j-a)) :
    cost z w ≠ z j := by
  intro he
  have h₁ := hs w [j] (he.trans (cost_one _ _).symm)
  obtain ⟨v,hv,hb⟩ := h.bal
  have ht : position p.top x j-a ∈ piece p.top x i :=
    ⟨by linarith only [h.eq,ha.2],by linarith only [h.eq,ha.1]⟩
  have hf : follows p x [i] (position p.top x j-a) (p.iet x (position p.top x j-a)) := by
    rw [follows,follows]
    exact ⟨ht,rfl⟩
  have hc : cost (height p v) w = cost (height p v) [i] :=
    (roof_eq hp h₁ v).trans ((cost_one _ j).trans (hb.symm.trans (cost_one _ _).symm))
  have e := end_unique hp hx hv hu hf hc
  rw [hp.iet_apply hx ht] at e
  apply h.ne
  unfold Rows.jump
  linarith only [e]

end Edge

end PMix.Fixed
