module

public import PCoeff.TraceIntegral
public import PCoeff.Scales

/-! # Summing scale increments by weighted Cauchy -/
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


def energy (P : Law ι) (R : ℝ) (f : ι → Space d → ℝ) :=
  ∫ z, cone R z * P.avg fun i ↦ f i z ^ 2

theorem two_square (a b x y : ℝ) :
    a*b*y^2 ≤ (a+b)*b*x^2 + (a+b)*a*(y-x)^2 := by
  linarith only [sq_nonneg (b*x - a*(y-x))]

variable {f g : ι → Space d → ℝ} {a b C : ℝ}

theorem energy_int (P : Law ι) (R : ℝ) (hf : ∀ i, Continuous (f i)) :
    Integrable (fun z ↦ cone R z * P.avg (fun i ↦ f i z ^ 2)) volume :=
  cone_weight R (P.avg_cont (f := fun i z ↦ f i z^2) (fun i ↦ (hf i).pow 2))

theorem energy_step (P : Law ι) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : energy P R f ≤ C*a^2)
    (h' : energy P R (fun i z ↦ g i z - f i z) ≤ C*b^2) :
    energy P R g ≤ C*(a+b)^2 := by
  have hi := energy_int P R hf
  have hj := energy_int P R hg
  have hk := energy_int P R (f := fun i z ↦ g i z - f i z) (fun i ↦ (hg i).sub (hf i))
  have h₁ : a*b*energy P R g ≤
      (a+b)*b*energy P R f + (a+b)*a*energy P R (fun i z ↦ g i z-f i z) := by
    unfold energy
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi.const_mul _) ) (hk.const_mul _)]
    refine integral_mono (hj.const_mul _) ((hi.const_mul _).add (hk.const_mul _)) (fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [mul_left_comm (a*b),mul_left_comm ((a+b)*b),mul_left_comm ((a+b)*a),← mul_add]
    rw [← P.left (a*b),← P.left ((a+b)*b),← P.left ((a+b)*a),← P.add]
    exact mul_le_mul_of_nonneg_left (P.mono fun i ↦ two_square a b _ _) (cone_nn _ _)
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  refine h₁.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos (add_pos ha hb) hb).le,
    mul_le_mul_of_nonneg_left h' (mul_pos (add_pos ha hb) ha).le]

theorem telescope (P : Law ι) (F : ℕ → ι → Space d → ℝ) (hC : 0 ≤ C)
    (hf : ∀ n i, Continuous (F n i)) (h0 : energy P R (F 0) ≤ C) (N : ℕ)
    (h : ∀ n < N, energy P R (fun i z ↦ F (n+1) i z-F n i z) ≤ C*mesh n^2) :
    energy P R (F N) ≤ C*9 := by
  have hh : ∀ n ≤ N, energy P R (F n) ≤ C*(3-2*mesh n)^2 := by
    intro n
    induction n with
    | zero => intro _; norm_num [mesh]; exact h0
    | succ n ih =>
      intro hn
      have hp : 0 < 3-2*mesh n := by linarith [mesh_le n]
      rw [mesh_next,show 3-2*(mesh n/2) = 3-2*mesh n+mesh n by ring]
      exact energy_step P hp (mesh_pos n) (hf n) (hf (n+1)) (ih (by omega)) (h n hn)
  refine (hh N le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hC)
  nlinarith [mesh_pos N,mesh_le N]

end Radial

end PMix.Fixed
