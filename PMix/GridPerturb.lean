module

public import PMix.GridBound

/-! # Product-phase perturbations of a Fourier matrix -/

@[expose] public section
noncomputable section
open Finset
namespace PMix.Tower.Grid

variable {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {N B : ℝ}

def twist (a x : ℕ → ℂ) (n : ℕ) (i : ℕ) := a i * x i ^ n

theorem energy_twist (a : ℕ → ℂ) {x : ℕ → ℂ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (n : ℕ) :
    energy s (twist a x n) ≤ energy s a := by
  refine sum_le_sum fun i hi ↦ ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [twist,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx i hi))

theorem test_series (a b x y : ℕ → ℂ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z^n / n.factorial * test s t K (twist a x n) (twist b y n))
      (test s t (fun i j ↦ K i j * Complex.exp (z * x i * y j)) a b) := by
  simp only [test,twist,mul_sum]
  refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
  have h := (NormedSpace.expSeries_div_hasSum_exp (z * x i * y j)).mul_left (a i * K i j * b j)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  · funext n
    simp only [mul_pow]
    ring
  ring

theorem Controlled.perturb (h : Controlled s t K N B) (hB : 0 ≤ B) (hN : 0 ≤ N)
    {x y : ℕ → ℂ} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ j ∈ t, ‖y j‖ ≤ 1)
    (z : ℂ) :
    Controlled s t (fun i j ↦ K i j * Complex.exp (z * x i * y j)) N (Real.exp ‖z‖ * B) := by
  intro a b
  let C := B * (energy s a + N * energy t b) / 2
  have hr := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).mul_right C
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hc : ‖test s t (fun i j ↦ K i j * Complex.exp (z * x i * y j)) a b‖ ≤
      Real.exp ‖z‖ * C := by
    refine (test_series a b x y z).norm_le_of_bounded hr fun n ↦ ?_
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := (h (twist a x n) (twist b y n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (energy_twist a hx n)
        (mul_le_mul_of_nonneg_left (energy_twist b hy n) hN)) hB)
    dsimp [C]
    linarith only [hh]
  dsimp [C] at hc
  linarith only [hc]

theorem Controlled.phase (h : Controlled s t K N B) (hB : 0 ≤ B) (hN : 0 ≤ N)
    {x y : ℕ → ℝ} {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : ∀ i ∈ s, |x i| ≤ X) (hy : ∀ j ∈ t, |y j| ≤ Y) :
    Controlled s t (fun i j ↦ K i j * Tower.phase (x i * y j)) N
      (Real.exp (2 * Real.pi * X * Y) * B) := by
  let z := Complex.I * ↑(2 * Real.pi * X * Y)
  have he : ‖z‖ = 2 * Real.pi * X * Y := by
    unfold z
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * X * Y)]
  have h₁ : ∀ i ∈ s, ‖((x i / X : ℝ) : ℂ)‖ ≤ 1 := by
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hX]
    exact (div_le_one hX).mpr (hx i hi)
  have h₂ : ∀ j ∈ t, ‖((y j / Y : ℝ) : ℂ)‖ ≤ 1 := by
    intro j hj
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hY]
    exact (div_le_one hY).mpr (hy j hj)
  have hp := h.perturb hB hN h₁ h₂ z
  have hp' (i j : ℕ) : z * ↑(x i / X) * ↑(y j / Y) = Complex.I * ↑(2*Real.pi*(x i*y j)) := by
    unfold z
    rw [mul_assoc, mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    field_simp
  simpa only [he,hp',Tower.phase] using hp

end PMix.Tower.Grid
