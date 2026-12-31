module

public import PMix.GridPerturb
public import PMix.GridFourier

/-! # A jittered grid on both sides of a finite Fourier matrix -/

@[expose] public section
noncomputable section
open Finset Real
namespace PMix.Tower.Grid

variable {s t : Finset ℕ} {M D : ℕ} {S B C : ℝ} {v : ℕ → ℤ} {x u : ℕ → ℝ}

theorem grid_phase (hM : 0 < M) (hD : 0 < D) (hS : 0 < S)
    (v : ℕ → ℤ) (x u : ℕ → ℝ) :
    (fun i j ↦ phase (x i * u j)) =
      fun i j ↦ fourier (D*M) v (D*i) j *
        phase ((x i * S - i) * (u j / S)) *
        phase (((i:ℝ) / S) * (u j - v j * S / M)) := by
  funext i j
  rw [fourier,← phase_add,← phase_add]
  congr 1
  push_cast
  field_simp
  ring

theorem grid_energy (hM : 0 < M) (hD : 0 < D) (hS : 0 < S)
    (hB : 0 < B) (hC : 0 < C)
    (hv : ∀ j ∈ t, ∀ l ∈ t, j ≠ l → v j ≠ v l ∧ |((v j : ℝ) - v l)| < ((D*M:ℕ) : ℝ))
    (hi : ∀ i ∈ s, i < M) (hiB : ∀ i ∈ s, (i:ℝ) / S ≤ B)
    (hx : ∀ i ∈ s, |x i * S - i| ≤ 1)
    (hu : ∀ j ∈ t, |u j / S| ≤ C)
    (herr : ∀ j ∈ t, |u j - v j * S / M| ≤ 1) (b : ℕ → ℂ) :
    energy s (fun i ↦ ∑ j ∈ t, phase (x i * u j) * b j) ≤
      (exp (2*π*B*1) * (exp (2*π*1*C) * 1))^2 * ((D*M:ℕ) : ℝ) * energy t b := by
  have hinj : Set.InjOn (fun i ↦ D*i) (↑s) :=
    fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hD he
  have h := controlled_fourier (Nat.mul_pos hD hM) hv hinj
    (fun i hi' ↦ Nat.mul_lt_mul_of_pos_left (hi i hi') hD)
  have h₁ := h.phase zero_le_one (Nat.cast_nonneg _) one_pos hC hx hu
  have h₂ := h₁.phase (by positivity) (Nat.cast_nonneg _) hB one_pos
    (x := fun i ↦ (i:ℝ) / S)
    (fun i hi' ↦ by rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℝ) / S)]; exact hiB i hi') herr
  change energy s (image t (fun i j ↦ phase (x i * u j)) b) ≤ _
  rw [grid_phase hM hD hS v]
  exact h₂.energy_le (by positivity) b

end PMix.Tower.Grid
