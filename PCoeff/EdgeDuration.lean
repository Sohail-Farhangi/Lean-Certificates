module

public import PCoeff.EdgeRetime
public import PCoeff.EdgeLoss

/-! # A successful class must pay at least one roof height -/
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


theorem duration (hp : p.Valid) (hz : ∀ i, 0 < height p z i) (h : Match p x v a b) :
    ∃ i, height p z i ≤ height p z ⬝ᵥ v := by
  obtain ⟨w,hw,_,he⟩ := h
  cases w with
  | nil => contradiction
  | cons i w =>
    refine ⟨i,?_⟩
    rw [← roof_eq hp he,show i::w = [i]++w from rfl]
    change _ ≤ cost _ _
    rw [cost_add,cost_one]
    exact le_add_of_nonneg_right (cost_nn hz w)

theorem good_nonempty (h : 0 < value p x z v s) : (good p x v s).Nonempty := by
  by_contra! he
  simp [value,weight,tally,share,he] at h

theorem duration_of_value (hp : p.Valid) (hz : ∀ i, 0 < height p z i)
    (h : 0 < value p x z v s) : ∃ i, height p z i ≤ height p z ⬝ᵥ v :=
  let ⟨_,ht⟩ := good_nonempty h
  duration hp hz ht.2.2

end Edge

end PMix.Fixed
