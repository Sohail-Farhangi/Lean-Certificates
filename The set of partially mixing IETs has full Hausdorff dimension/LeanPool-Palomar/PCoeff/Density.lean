module

public import PCoeff.Radial
public import PCoeff.Lift

/-! # Densities for randomized rays and their support -/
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


def cloud (Q : Law κ) (t : κ → ℝ) (r : ℝ) (c y z : Space d) :=
  Q.avg (fun j ↦ smooth r (c + t j • z + y))

theorem cloud_nn (hr : 0 < r) (Q : Law κ) (t : κ → ℝ) (c y z : Space d) :
    0 ≤ cloud Q t r c y z := Q.pos (fun _ ↦ smooth_pos hr _)

theorem cloud_cont (hr : 0 < r) (Q : Law κ) (t : κ → ℝ) (c y : Space d) :
    Continuous (cloud Q t r c y) := by
  apply Q.avg_cont (f := fun j z ↦ smooth r (c+t j • z+y))
  intro j
  exact (smooth_cont hr d).comp (by fun_prop)

theorem cloud_support (hr : 0 < r) {c y z : Space d}
    (h : cloud Q t r c y z ≠ 0) :
    ∃ j, ‖c + t j • z + y‖ < 2*r := by
  by_contra! hn
  exact h (by simp only [cloud,fun j ↦ smooth_zero hr (hn j),Q.const])

theorem cloud_mass (hr : 0 < r) (Q : Law κ) (ht : ∀ j, t j ∈ Icc (1:ℝ) 2)
    (c y : Space d) : ((2:ℝ)^d)⁻¹ ≤ ∫ z, cloud Q t r c y z := by
  have ht' : ∀ j, 0 < t j := fun j ↦ zero_lt_one.trans_le (ht j).1
  have hi (j : κ) : Integrable (fun z ↦ smooth r (c+t j • z+y)) volume := by
    apply line_int ((smooth_cont hr d).comp (by fun_prop)) (c+y) (2*r) (ht' j).ne'
    intro z hz
    rw [Function.comp_apply,add_right_comm]
    exact smooth_zero hr hz.le
  unfold cloud
  rw [Q.avg_integral hi]
  refine (Q.const _).symm.trans_le (Q.mono fun j ↦ ?_)
  simp_rw [add_right_comm c _ y]
  rw [integral_affine (smooth r),smooth_one hr,mul_one,abs_of_pos (ht' j)]
  exact inv_anti₀ (pow_pos (ht' j) _) (pow_le_pow_left₀ (ht' j).le (ht j).2 _)

theorem cloud_all (P : Law ι) (y : ι → Space d) (Q : Law κ) (t : κ → ℝ) (n : ℕ)
    (c : Space d) :
    marginal P (fun i ↦ cloud Q t (rad n) c (y i)) = shot P y Q t n c := by
  funext z
  unfold marginal shot cloud blur
  rw [Q.prod_avg]
  exact P.swap Q (fun i j ↦ smooth (rad n) (c+t j • z+y i))

end Radial

end PMix.Fixed
