module

public import PCoeff.Grid
public import PCoeff.RadialPairs

/-! # Removing the time grid from the radial estimate -/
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


theorem uniform_spread {m : ℕ} (hm : 0 < m) (hτ : 0 ≤ τ) (hh : 1 ≤ τ*m) :
    (uniform hm).Spread time τ 3 := by
  classical
  intro x
  rw [uniform_prob]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<m)).mpr
  refine (grid_count hm x τ hτ _ (fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans ?_
  linarith

theorem rad_anti : Antitone rad := by
  intro n m h
  apply pow_le_pow_left₀ (mesh_pos m).le
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem resolution (N : ℕ) : ∃ m : ℕ, 0 < m ∧ 1 ≤ rad N * m := by
  obtain ⟨m,h⟩ := exists_nat_gt (1/rad N)
  have hm : (0:ℝ) < m := (div_pos zero_lt_one (rad_pos N)).trans h
  exact ⟨m,Nat.cast_pos.mp hm,((div_lt_iff₀' (rad_pos N)).mp h).le⟩

theorem close_pairs {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d} {B V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (N : ℕ) (hp : ∀ n < N, P.Bound y (rad n) ((2:ℝ)^n*A))
    (ht : ∀ n < N, T.Bound v (rad n) ((2:ℝ)^n*B))
    {D : γ → ι → ι → ℝ} (h : ∀ i, Tubes (D i) y (v i) R V (rad N)) :
    T.avg (fun a ↦ P.avg (fun i ↦ P.avg (D a i))) ≤
      2 * V * (totalCost d R A B 3 * 9) * (2:ℝ)^d * (2:ℝ)^d := by
  obtain ⟨m,hm,h'⟩ := resolution N
  have hs : ∀ n < N, (uniform hm).Spread time (gapSize n) 3 := by
    intro n hn
    apply uniform_spread hm (gap_pos n).le
    exact h'.trans (mul_le_mul_of_nonneg_right
      ((rad_anti hn.le).trans (rad_le n)) (Nat.cast_nonneg _))
  have hx := radial_pairs hA hB hR hV N hp hs ht time_mem h
  rw [← div_eq_mul_inv,← div_eq_mul_inv] at hx
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hx
  exact hx

end Radial

end PMix.Fixed
