module

public import PMix.AffineGrowth

/-! # Preparing directions and allowing finitely many terminal corrections -/
@[expose] public section
noncomputable section
open Matrix Filter
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {ι η : Type*} {A : ι → Square k} {M N : Square k}

theorem col_mul (M N : Square k) (i : Fin k) : (M*N).col i = M *ᵥ N.col i := rfl

theorem Separating.affine (h : Separating A) (ha : ∀ i, IsUnit (A i))
    [Finite η] {P : η → Square k} (hp : ∀ i, IsUnit (P i))
    {i j : Fin k} (hc : cross (N.col i) (N.col j) ≠ 0)
    (hr : ∀ m : ℕ, ∃ (r : η), ∃ w, multiply A w = (M + (m:ℝ) • N) * P r) :
    Boosts A := by
  rintro ⟨x,y⟩ hz
  obtain ⟨v,hv⟩ := h.hit ha hc (pairs_ne hz)
  let D := multiply A v
  have hne : push (D * N) (cross x y) ≠ 0 := by
    rw [push_mul,push_cross,push_cross]
    intro he
    apply hv
    rw [test_columns]
    exact congrFun (congrFun he i) j
  have hall : ∀ᶠ m : ℕ in atTop, ∀ r, (x,y) ∈ boosts
      ((D * M) * P r + (m:ℝ) • ((D * N) * P r)) := by
    apply eventually_all.mpr
    intro r
    apply affine_large
    rw [← push_cross,push_mul]
    intro he
    apply hne
    rw [← push_inverse (hp r) (push (D * N) (cross x y)),he,map_zero]
  obtain ⟨m,hm⟩ := hall.exists
  obtain ⟨r,w,hw⟩ := hr m
  refine ⟨v ++ w,?_⟩
  rw [multiply_append,hw,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul]
  exact hm r

end PMix.Wedge
