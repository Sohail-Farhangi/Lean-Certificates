module

public import IET.LocalDepth

/-! # Exact cancellation of intermediate width factors -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix

variable {ι : Type*} [Fintype ι] {a b : ℝ} {u v w : ι → ℝ}

theorem normalized_mul (A B : Matrix ι ι ℂ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (ha : 0 < a) (hb : 0 < b) :
    normalized (B * A) u w (a*b) = normalized B u v b * normalized A v w a := by
  ext i j
  simp only [normalized, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : Real.sqrt (u i / (a*b*w j)) =
      Real.sqrt (u i / (b*v k)) * Real.sqrt (v k / (a*w j)) := by
    rw [← Real.sqrt_mul (div_nonneg (hu i).le (mul_pos hb (hv k)).le)]
    congr 1
    have hh := hv k
    have hj := hw j
    field_simp
  rw [he,Complex.ofReal_mul]
  ring

variable [DecidableEq ι] {Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ]
  {g : ι → Δ}

omit [Fintype ι] in
theorem normalized_identity (ξ : Phase Δ) (hv : ∀ i, 0 < v i) :
    normalized (matrix g (twist ξ) (fun i => [i])) v v 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [normalized,matrix,row,starts,twist,wave_zero,(hv i).ne']
  simp [normalized,matrix,row,starts,h]

omit [Fintype ι] in
theorem matrix_comp (D : Δ →+ Γ) (ξ : Phase Γ) (words : ι → List ι) :
    matrix g (twist (Clock.pull D ξ)) words = matrix (D ∘ g) (twist ξ) words := by
  ext i j
  rw [show twist (Clock.pull D ξ) = twist ξ ∘ D from rfl]
  simpa only [matrix, Matrix.of_apply, map_zero] using
    (row_transport g D (twist ξ) (words i) 0 j).symm

end IET.Mass
end
