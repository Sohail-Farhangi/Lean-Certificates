module

public import PCoeff.BarNext

/-! # Measuring both sides of a high column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

open Finset

theorem pair_ge (hz : z ∈ cone p) (hu : a ≤ Suspend.up p z i) (hd : a ≤ dn p z j)
    (x : Fin k → ℝ) (G : Set ℝ) :
    a * (share G (piece p.top x i) + share G (piece p.bottom x j)) ≤ weight p x z G := by
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right hu measureReal_nonneg).trans ?_)
    ((mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans ?_)
  · exact single_le_sum (f:=fun i ↦ Suspend.up p z i * share G (piece p.top x i))
      (fun i _ ↦ mul_nonneg (hz.1 i) measureReal_nonneg) (mem_univ i)
  exact single_le_sum (f:=fun i ↦ dn p z i * share G (piece p.bottom x i))
    (fun i _ ↦ mul_nonneg (hz.2 i) measureReal_nonneg) (mem_univ j)

theorem spread (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (hu : a ≤ Suspend.up p z i) (hd : a ≤ dn p z j) (v : Fin k → ℝ) (s : ℝ) :
    let H := (good p x v s)ᶜ
    value p x z v s + a * (share H (piece p.top x i) + share H (piece p.bottom x j))
      ≤ height p z ⬝ᵥ x := by
  exact (add_le_add le_rfl (pair_ge hz hu hd x _)).trans_eq
    (weight_compl (meas_good _ _ _ _) p hx z)


theorem right_bar (hp : p.Valid) (hs : Isolated p x w) (hz : z ∈ cone p)
    (ht : After p.top w i) (hb : After p.bottom w j)
    (h₀ : ∀ m, 0 < height p z m) (hx : ∀ i, 0 < x i)
    (h : ∀ i, |s| ≤ x i) (v : Fin k → ℝ) :
    min (Suspend.up p z w + z w) (dn p z w - z w) * |s| ≤
      height p z ⬝ᵥ x - value p x z v s := by
  have hm := next_miss hp hx ht hb hs h₀ h v
  have h₁ := spread hx hz (min_le_left (Suspend.up p z i) (dn p z j)) (min_le_right _ _) v s
  rw [show Suspend.up p z w + z w = Suspend.up p z i from (ht z).symm,
    show dn p z w - z w = dn p z j by unfold dn; rw [hb z]; ring]
  exact (mul_le_mul_of_nonneg_left hm (le_min (hz.1 _) (hz.2 _))).trans (le_sub_iff_add_le'.mpr h₁)

end Hinge

end Prism
end PMix.Fixed
