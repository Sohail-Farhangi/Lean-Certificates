module

public import PCoeff.AngleSize

/-! # Exponential width of the bad normal bands -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate Real
variable {H : ℤ → Box S} {β : ℝ}


def thickness (T : ℝ) (j : ℕ) := 4*exp (-(T/2)*j)

theorem thickness_pos (T : ℝ) (j : ℕ) : 0 < thickness T j := by
  unfold thickness
  positivity

theorem bad_band (h : W.Joined H) (hj : W.N ≤ j) (hv : v₀ ∈ tests W H c j)
    (ht : t ∈ Icc (1:ℝ) 2) (he : |entrance S q y ⬝ᵥ v₀| < exp (T/2*j)) :
    |normalMap S q (unit v₀) (t • y)| < thickness T j := by
  have hn := norm_pos_iff.mpr (never_zero W h hj hv)
  rw [unit,map_smul (normalMap S q),_root_.smul_apply,map_smul,normal_eval,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hn),abs_of_nonneg (zero_le_one.trans ht.1),
    inv_mul_lt_iff₀ hn]
  have hf := mul_lt_mul_of_pos_right (magnitude W h hj hv)
    (exp_pos (-(T/2)*j))
  rw [← exp_add,show T*j+ -(T/2)*(j:ℝ) = T/2*j by ring] at hf
  unfold thickness
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  linarith only [he,hf]

end Bridge

end Mosaic

end PMix.Fixed
