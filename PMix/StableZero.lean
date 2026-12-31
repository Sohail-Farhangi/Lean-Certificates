module

public import PMix.Bend
public import PMix.Pivot

/-! # Separation by the coordinate shears -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {J : Square k} {V : Submodule ℝ (Blade k)}

theorem Stable.zero (h : Stable J V) (hu : IsUnit J) (hJ : Jᵀ = -J)
    (hv : Thin V) {x y : Row k} (hx : cross x y ∈ V) : cross x y = 0 := by
  obtain ⟨a,b,ha,ht⟩ := hv
  by_cases hp : x ⬝ᵥ a = 0
  · by_contra hn
    obtain ⟨u,hs,h₁,h₂⟩ := spoke_nonzero (cross_left_ne hn) (col_ne hu (cross_left_ne ha))
    have he : (x ᵥ* bend J u 1) ⬝ᵥ a ≠ 0 := by
      rw [bend_dot,hp,zero_add,one_mul]
      exact mul_ne_zero h₁ h₂
    have hz := h.zero_at_pivot hu ha ht (h _ hs _ _ hx) he
    rw [← push_cross] at hz
    apply hn
    rw [← push_inverse (bend_unit hJ u 1) (cross x y),hz,map_zero]
  · exact h.zero_at_pivot hu ha ht hx hp

end PMix.Wedge
