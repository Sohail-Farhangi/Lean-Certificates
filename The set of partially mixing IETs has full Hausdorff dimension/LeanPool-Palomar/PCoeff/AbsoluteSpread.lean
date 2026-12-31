module

public import PCoeff.AbsolutePositive

/-! # A common lower ratio and spread for reduced returns -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)


include C
theorem mat_ratio (hl : B.Lit J) (u : Gaps p A J) (x y z : Fin B.dim) :
    (bound (product ℝ A))⁻¹ * B.mat u x z ≤ B.mat u x y := by
  rw [B.mat_entry,B.mat_entry,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hh : 0 ≤ (B.cut * product ℝ J * product ℝ u.val) x i := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ ↦ mul_nonneg (hl x j).le (u.property.1.positiveColumns.nonneg j i)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hh
  exact (inv_mul_le_iff₀ (bound_pos _)).mpr
    (((le_abs_self _).trans (bound_entry _ _ _)).trans
      (le_mul_of_one_le_right (bound_pos _).le (one_le_product (C.lp _ _))))

theorem mat_grows (hp : p.Valid) (hl : B.Lit J) (u : Gaps p A J) (x : Fin B.dim) :
    B.dim ≤ Wedge.total ((B.mat u).row x) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Wedge.total,Matrix.row_apply]
    using sum_le_sum (s := Finset.univ) (fun y _ ↦ B.mat_ge C hp hl u x y)

theorem spread (hp : p.Valid) (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ δ : ℝ, 0 < δ ∧ δ * B.dim ≤ 1 ∧ ∀ i : Gaps p A J, Admissible δ (B.mat i) := by
  let c := (bound (product ℝ A))⁻¹
  have hc := inv_pos.mpr (bound_pos (product ℝ A))
  have hg : c ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hd : 0 < (B.dim:ℝ) := by exact_mod_cast (show 0 < B.dim by omega)
  have he := div_mul_cancel₀ c hd.ne'
  refine ⟨c / B.dim,div_pos hc hd,he.trans_le hg,fun i ↦
    Admissible.of_ratio (fun x y ↦ (B.mat_pos C hl i x y).le) ?_ (B.mat_unit C hp i) ?_⟩
  · intro x
    refine le_trans ?_ (B.mat_grows C hp hl i x)
    exact_mod_cast (show 1 ≤ B.dim by omega)
  rw [he]
  exact B.mat_ratio C hl i

end Frame

end Absolute

end PMix.Fixed
