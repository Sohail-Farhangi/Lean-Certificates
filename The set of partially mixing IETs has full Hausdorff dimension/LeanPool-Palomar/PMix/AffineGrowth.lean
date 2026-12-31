module

public import PMix.Boost
public import PMix.OrbitHit
public import PMix.Chunk

/-! # An affine matrix ray with rank at least two at infinity -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y : Row k} {M N : Square k}

theorem size_affine (M N : Square k) (t : ℝ) :
    size (t • M + N) = t * size M + size N := by
  simp only [size,total,row_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    sum_add_distrib,mul_sum]

theorem affine_large (h : cross (x ᵥ* N) (y ᵥ* N) ≠ 0) (M : Square k) :
    ∀ᶠ n : ℕ in atTop, (x,y) ∈ boosts (M + (n : ℝ) • N) := by
  obtain ⟨a,b,hb⟩ : ∃ a b, cross (x ᵥ* N) (y ᵥ* N) a b ≠ 0 := by
    by_contra! hh
    exact h (funext fun i ↦ funext fun j ↦ hh i j)
  have near : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      2 * t * size (t • M + N) < |cross (x ᵥ* (t • M + N)) (y ᵥ* (t • M + N)) a b| := by
    apply (isOpen_lt (f := fun t : ℝ ↦ 2 * t * size (t • M + N))
      (g := fun t : ℝ ↦ |cross (x ᵥ* (t • M + N)) (y ᵥ* (t • M + N)) a b|) ?_ ?_).mem_nhds
    · simpa using abs_pos.mpr hb
    · simp only [size_affine]; fun_prop
    · simp only [vecMul_add,vecMul_smul,cross]; fun_prop
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually near,eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  let D := M + (n:ℝ) • N
  have he : (n:ℝ)⁻¹ • M + N = (n:ℝ)⁻¹ • D := by
    unfold D
    rw [smul_add,inv_smul_smul₀ hn0.ne']
  have hs : size ((n:ℝ)⁻¹ • D) = (n:ℝ)⁻¹ * size D := by
    simp only [size,total,row_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  have hc : cross (x ᵥ* ((n:ℝ)⁻¹ • D)) (y ᵥ* ((n:ℝ)⁻¹ • D)) a b =
      (n:ℝ)⁻¹ ^ 2 * cross (x ᵥ* D) (y ᵥ* D) a b := by
    simp only [vecMul_smul,cross,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,hs,hc,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹ ^ 2)] at hn
  refine ⟨a,b,lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ (n:ℝ)⁻¹ ^ 2)⟩
  change _ * (2 * size D) < _ * |cross (x ᵥ* D) (y ᵥ* D) a b|
  convert hn using 1
  ring

end PMix.Wedge
