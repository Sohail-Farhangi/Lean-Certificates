module

public import PMix.Spokes

/-! # A subspace invariant under the basic shears cannot trap a two-plane -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {u x y a b : Row k} {J M : Square k}

theorem col_ne (h : IsUnit J) (ha : a ≠ 0) : J *ᵥ a ≠ 0 := by
  intro he
  have hh := congrArg (fun t ↦ J⁻¹ *ᵥ t) he
  simp only [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),
    one_mulVec,mulVec_zero] at hh
  exact ha hh

theorem cross_left_ne (h : cross x y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (by funext i j; simp [cross])

theorem cross_sub_ne {c d : ℝ} (h : cross x y ≠ 0) (hc : c ≠ 0) :
    c • y - d • x ≠ 0 := by
  intro he
  have hv := sub_eq_zero.mp he
  apply h
  funext i j
  apply mul_left_cancel₀ hc
  have ha : c * y i = d * x i := congrFun hv i
  have hb : c * y j = d * x j := congrFun hv j
  change c * (x i * y j - x j * y i) = c * 0
  linear_combination x i * hb - x j * ha

def Stable (J : Square k) (V : Submodule ℝ (Blade k)) : Prop :=
  ∀ u, Spoke u → ∀ x y, cross x y ∈ V →
    cross (x ᵥ* bend J u 1) (y ᵥ* bend J u 1) ∈ V

theorem Stable.zero_at_pivot {V : Submodule ℝ (Blade k)} (h : Stable J V)
    (hu : IsUnit J) (ha : cross a b ≠ 0) (ht : ∀ z ∈ V, test a b z = 0)
    (hx : cross x y ∈ V) (hp : x ⬝ᵥ a ≠ 0) : cross x y = 0 := by
  by_contra hn
  obtain ⟨u,hsp,h₁,h₂⟩ := spoke_nonzero
    (cross_sub_ne (d := y ⬝ᵥ a) hn hp)
    (col_ne hu (cross_sub_ne (d := x ⬝ᵥ b) ha hp))
  have he := ht _ hx
  have he' := ht _ (h u hsp x y hx)
  rw [test_cross] at he
  simp only [test_cross,bend_dot,one_mul] at he'
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h₁
  rw [mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul] at h₂
  apply mul_ne_zero h₁ h₂
  linear_combination (x ⬝ᵥ a) * he' - (x ⬝ᵥ a + (x ⬝ᵥ u) * (u ⬝ᵥ (J *ᵥ a))) * he

end PMix.Wedge
