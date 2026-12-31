module

public import PCoeff.Pivot
public import PCoeff.RowProduct

/-! # One normalized entry of the defect form is bounded from below -/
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


variable {u B : ℝ}

def defect (p : Rows (Fin k)) (u : ℝ) (F : Matrix (Fin k) (Fin k) ℤ) :=
  F.map (Int.cast : ℤ → ℝ) - u • form p

theorem int_gap (hu : u ≤ 1/2) (a : ℤ) : u ≤ |(a:ℝ)-u| := by
  rcases le_or_gt a 0 with h|h
  · have ha : (a:ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith only [ha]) (neg_le_abs _)
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  exact le_trans (by linarith only [ha,hu]) (le_abs_self _)

theorem product_pivot (hp : Standard p) (h : Walk p l p)
    (hB : 0 ≤ B) (hi : ∀ x, ‖(product ℝ l)⁻¹ *ᵥ x‖ ≤ B * ‖x‖)
    (hu : u ≤ 1/2) (F : Matrix (Fin k) (Fin k) ℤ) :
    ∃ i j, u ≤ k * (|(defect p u F * product ℝ l) i j| * B) := by
  obtain ⟨i,s,he⟩ := hp.pivot
  let H := defect p u F * product ℝ l
  have : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |H i j|) Finset.univ_nonempty
  refine ⟨i,j,?_⟩
  have hh := row_bound (i:=i) (j:=s) H (product ℝ l)⁻¹
    (fun a ↦ hj a (mem_univ a)) (fun a ↦ inverse_entry l hi hB a s)
  unfold H at hh
  rw [Matrix.mul_assoc,mul_nonsing_inv _ (by rw [h.det_product]; exact isUnit_one),
    Matrix.mul_one] at hh
  refine le_trans ?_ hh
  rw [defect,Matrix.sub_apply,Matrix.smul_apply,he,smul_eq_mul,mul_one,Matrix.map_apply]
  exact int_gap hu _

end Suspend

end PMix.Fixed
