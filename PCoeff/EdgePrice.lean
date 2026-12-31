module

public import PCoeff.EdgeCompl

/-! # Counting a pair of failed strips with a common price -/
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


theorem weight_ge (hz : z ∈ cone p) (hu : a ≤ Suspend.up p z j) (hd : a ≤ dn p z j)
    (x : Fin k → ℝ) (G : Set ℝ) :
    a * (share G (piece p.top x j) + share G (piece p.bottom x j)) ≤ weight p x z G := by
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right hu measureReal_nonneg).trans ?_)
    ((mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans ?_)
  · exact single_le_sum (f:=fun i ↦ Suspend.up p z i * share G (piece p.top x i))
      (fun i _ ↦ mul_nonneg (hz.1 i) measureReal_nonneg) (mem_univ j)
  exact single_le_sum (f:=fun i ↦ dn p z i * share G (piece p.bottom x i))
    (fun i _ ↦ mul_nonneg (hz.2 i) measureReal_nonneg) (mem_univ j)

theorem price (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (hu : a ≤ Suspend.up p z j) (hd : a ≤ dn p z j) (v : Fin k → ℝ) (s : ℝ) :
    let H := (good p x v s)ᶜ
    value p x z v s + a * (share H (piece p.top x j) + share H (piece p.bottom x j))
      ≤ height p z ⬝ᵥ x := by
  exact (add_le_add le_rfl (weight_ge hz hu hd x _)).trans_eq
    (weight_compl (meas_good _ _ _ _) p hx z)

end Edge

end PMix.Fixed
