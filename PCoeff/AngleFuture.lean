module

public import PCoeff.AngleBound
public import PCoeff.AngleUnroll

/-! # A normal is nearly orthogonal to its entire cylinder -/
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


open PMix.Window.Gate
variable (H : ℤ → Box S)

theorem future_bound (j : ℕ) :
    ‖reduced S (point S.cut S.standard H 1 false) ᵥ* Wings.prod H 1 j‖ ≤ coeff S := by
  let l := (Radial.Plant.patch H 1 j).length
  have h := width_bound (S:=S) (part (unroll H) (seam H 1) l)
    (future_base S.cut (unroll H) (seam H 1+l))
  rw [future_word] at h
  rw [product_part]
  exact h

theorem orthogonal (hv : v₀ ∈ normals (Wings.future H) a c j j (Wings.prod H 1 j))
    (ht : t ∈ Icc (1:ℝ) 2) :
    |reduced S (t • point S.cut S.standard H 1 false) ⬝ᵥ v₀| ≤ 4*coeff S := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_,hu⟩ := prod_adm H 1 j
  have h := dual_bound hu.unit (slab_normal H j z) (coeff_pos S) (future_bound H j)
  rw [reduced_scale,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg (zero_le_one.trans ht.1)]
  exact (mul_le_mul ht.2 h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Bridge

end Mosaic

end PMix.Fixed
