module

public import PCoeff.Dyadic
public import PCoeff.Telescope
public import PCoeff.BaseBlur

/-! # A uniform finite-resolution radial bound -/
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


variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d} {B : ℝ}

def startCost (d : ℕ) (R : ℝ) :=
  (∫ z : Space d, cone R z)*((unit d)⁻¹)^2

def totalCost (d : ℕ) (R A B J : ℝ) := max (startCost d R) (stepCost d R A B J)

theorem start_energy (P : Law ι) (y : ι → Space d) (Q : Law κ) (t : κ → ℝ)
    (T : Law γ) (v : γ → Space d) (R : ℝ) :
    energy T R (fun i ↦ shot P y Q t 0 (v i)) ≤ startCost d R := by
  have h : ∀ i, Continuous (shot P y Q t 0 (v i)) :=
    fun i ↦ blur_cont (rad_pos _) _ _ _ _
  have hi := energy_int T R h
  unfold startCost
  rw [← integral_mul_const]
  refine integral_mono hi ((cone_int _).mul_const _) (fun z ↦ ?_)
  dsimp only
  refine mul_le_mul_of_nonneg_left (T.upper ?_) (cone_nn _ _)
  intro i
  unfold shot
  rw [show rad 0 = 1 by norm_num [rad,mesh]]
  exact blur_zero _ _ _ _ _

theorem radial_energy (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (N : ℕ) (hp : ∀ n < N, P.Bound y (rad n) ((2:ℝ)^n*A))
    (hq : ∀ n < N, Q.Spread t (gapSize n) J)
    (ht : ∀ n < N, T.Bound v (rad n) ((2:ℝ)^n*B)) :
    energy T R (fun i ↦ shot P y Q t N (v i)) ≤ totalCost d R A B J * 9 := by
  have h0 : 0 ≤ startCost d R := mul_nonneg (cone_total _ _) (sq_nonneg _)
  refine telescope T (fun n i ↦ shot P y Q t n (v i)) (h0.trans (le_max_left _ _))
    (fun n i ↦ blur_cont (rad_pos n) _ _ _ _) ((start_energy P y Q t T v R).trans (le_max_left _ _))
    N ?_
  intro n hn
  exact (dyadic hA hB hR n (hp n hn) (hq n hn) (ht n hn)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Radial

end PMix.Fixed
