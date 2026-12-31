module

public import PCoeff.OffSmall

/-! # An averaged off-diagonal estimate -/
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


theorem law_split {f : ι → ℝ} {U : Set ι} {C D B : ℝ}
    (hB : P.prob U ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ i, f i ≤ C) (h' : ∀ i ∉ U, f i ≤ D) : P.avg f ≤ D + C*B := by
  have h₁ : ∀ i, f i ≤ D+C*U.indicator (fun _ ↦ 1) i := by
    intro i
    by_cases hu : i ∈ U
    · rw [indicator_of_mem hu,mul_one]
      exact (h i).trans (le_add_of_nonneg_left hD)
    rw [indicator_of_notMem hu,mul_zero,add_zero]
    exact h' i hu
  refine (P.mono h₁).trans ?_
  rw [P.add,P.const,P.left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hC)

theorem reduce_off (hA : 0 ≤ A) (hR : 0 ≤ R) (hr : 0 < r)
    (hp : P.Bound y r A) {a D : ℝ} (h : r ≤ |a|) (hD : r/|a| ≤ D) (x : Space d) :
    |P.avg (fun i ↦ paired r (r/256) R a (y i-x))| ≤ D * (shellConst d R * A) := by
  refine (off_large hr (by positivity) (by linarith) hR hp h x).trans ?_
  rw [← mul_assoc D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hD (le_max_right _ _) (by positivity) ((by positivity : 0 ≤ r/|a|).trans hD)) hA

theorem off_avg (hA : 0 ≤ A) (hR : 0 ≤ R) (hr : 0 < r)
    (hτ : 0 < τ) (hτ' : r ≤ τ) (hτ'' : r ≤ τ*τ)
    (hp : P.Bound y r A) (hq : Q.Spread t τ J) (x : Space d) (u : ℝ) :
    Q.avg (fun i ↦ P.avg fun j ↦ paired r (r/256) R (t i-u) (y j-x)) ≤
      (1+J)*τ*(shellConst d R*A) := by
  let C := shellConst d R*A
  have hC : 0 ≤ C := mul_nonneg (shell_pos d hR).le hA
  rw [show (1+J)*τ*(shellConst d R*A) = τ*C+C*(J*τ) by dsimp [C]; ring]
  apply law_split (hq u) hC (mul_nonneg hτ.le hC)
  · intro i
    refine (le_abs_self _).trans ?_
    rcases le_total |t i - u| r with h | h
    · exact (off_small hr hR hp h x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
    simpa only [one_mul] using reduce_off hA hR hr hp h ((div_le_one (hr.trans_le h)).mpr h) x
  intro i hi
  have hi' : τ < |t i - u| := lt_of_not_ge hi
  exact (le_abs_self _).trans (reduce_off hA hR hr hp (hτ'.trans hi'.le)
    ((div_le_iff₀ (hτ.trans hi')).mpr
      (hτ''.trans (mul_le_mul_of_nonneg_left hi'.le hτ.le))) x)

end Radial

end PMix.Fixed
