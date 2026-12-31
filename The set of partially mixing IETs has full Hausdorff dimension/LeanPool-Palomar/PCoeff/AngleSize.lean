module

public import PCoeff.AngleFuture
public import PCoeff.AngleUniform

/-! # Normal size and angular separation on each ordinary cylinder -/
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


def tests (W : Wings S K L T n) (H : ℤ → Box S) (c : ℝ) (j : ℕ) :=
  normals (Wings.future H) W.test.test.B c j j (Wings.prod H 1 j)

def unit (v : Row j) := ‖v‖⁻¹ • v

theorem unit_eq {v : Row j} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hv)]

theorem magnitude (h : W.Joined H) (hj : W.N ≤ j) (hv : v₀ ∈ tests W H c j) :
    exp (T*j) < 2*‖v₀‖ := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
  rw [mul_comm T]
  exact (W.quality h (Or.inr le_rfl) hj).1.trans_le (slab_normal H j z).1

theorem never_zero (h : W.Joined H) (hj : W.N ≤ j) (hv : v₀ ∈ tests W H c j) :
    v₀ ≠ 0 := by
  have hh := (exp_pos _).trans (magnitude W h hj hv)
  intro he
  simp [he] at hh

end Bridge

end Mosaic

end PMix.Fixed
