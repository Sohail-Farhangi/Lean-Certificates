module

public import PCoeff.RauzyAtlas

/-! # Norm and normalized expansion in the width chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


theorem product_norm (h : Walk p l r) (z : Space k) :
    ‖product ℝ l *ᵥ z‖ ≤ Speed.length l * ‖z‖ := by
  have hk := (Nat.cast_nonneg _).trans (Speed.length_ge l)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg _))).mpr fun i ↦ ?_
  rw [mulVec,dotProduct,Speed.length_eq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h.positiveColumns.nonneg i j)]
  exact mul_le_mul (single_le_sum (fun s _ ↦ h.positiveColumns.nonneg s j) (mem_univ i))
    (norm_le_pi_norm _ _) (norm_nonneg _) (h.positiveColumns.col _).le

theorem width_upper (w : Block r A J n) (hx : x ∈ simplex k) :
    SectionMap.mass (product ℝ (spell w)) x ≤ k * exp ((gauge C M).roof n w) := by
  refine (mass_le_entries (C.loop w).positiveColumns.col hx).trans ?_
  rw [entries_walk]
  exact (size_bounds C M w).2

theorem width_norm (w : Block r A J n) (z : Space k) :
    ‖product ℝ (spell w) *ᵥ z‖ ≤ k * exp ((gauge C M).roof n w) * ‖z‖ :=
  (product_norm (C.loop w) z).trans
    (mul_le_mul_of_nonneg_right (size_bounds C M w).2 (norm_nonneg _))

theorem recover_dist (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    {a b : ℝ} (ha : 0 < a) :
    dist x y ≤ (1+k) * a * ‖a⁻¹ • x - b⁻¹ • y‖ := by
  have ht := simp_normal _ hx _ hy a⁻¹ b⁻¹
  have hu : ‖(a⁻¹-b⁻¹) • y‖ ≤ k * ‖a⁻¹ • x - b⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bound_simplex hy)).trans ht
  rw [dist_eq_norm,mul_comm (1+(k:ℝ)),mul_assoc,← inv_mul_le_iff₀ ha,
    ← Real.norm_of_nonneg (inv_pos.mpr ha).le,← norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le]
  rw [smul_sub]
  have he : a⁻¹ • x-a⁻¹ • y =
      (a⁻¹ • x-b⁻¹ • y) - (a⁻¹-b⁻¹) • y := by rw [sub_smul]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add le_rfl hu

end Return

end PMix.Fixed
