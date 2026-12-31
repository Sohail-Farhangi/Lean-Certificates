module

public import PCoeff.Tubes

/-! # Averaging close pairs over reverse centers -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d} {B V : ℝ}

theorem radial_pairs (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (N : ℕ) (hp : ∀ n < N, P.Bound y (rad n) ((2:ℝ)^n*A))
    (hq : ∀ n < N, Q.Spread t (gapSize n) J)
    (ht : ∀ n < N, T.Bound v (rad n) ((2:ℝ)^n*B))
    (ht' : ∀ i, t i ∈ Icc (1:ℝ) 2)
    {D : γ → ι → ι → ℝ} (h : ∀ i, Tubes (D i) y (v i) R V (rad N)) :
    T.avg (fun a ↦ P.avg (fun i ↦ P.avg (D a i))) * ((2:ℝ)^d)⁻¹ * ((2:ℝ)^d)⁻¹ ≤
      2 * V * (totalCost d R A B J * 9) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_energy hA hB hR N hp hq ht)
    (by positivity : 0 ≤ 2*V))
  have hi : ∀ i, Integrable (fun z ↦ cone R z*(shot P y Q t N (v i) z)^2) volume :=
    fun _ ↦ cone_weight R ((blur_cont (rad_pos N) _ _ _ _).pow 2)
  unfold energy
  simp only [← T.left]
  rw [T.avg_integral hi,← T.left,← T.right,← T.right]
  apply T.mono
  intro i
  have hh := ((h i).lifts (rad_pos N) Q ht').pair_bound P (by positivity)
    (fun j ↦ cloud_mass (rad_pos N) Q ht' (v i) (y j)) hV
  rw [cloud_all] at hh
  exact hh

end Radial

end PMix.Fixed
