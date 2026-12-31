module

public import PCoeff.IncidenceYoung
public import PCoeff.IncidenceSignalNear

/-! # Smoothing on the second variable and controlling the scale difference -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}


def modulus (k : ℕ) (D R M : ℝ) :=
  (1+5*(M*R)) + D * averageCost k D (R+2) M

theorem signal_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : Density μ (D/a) (a^8)) (hv : Density ν (D/a) (a^24))
    (ha : a ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hp : Active B X M) (hm : μ.real univ ≤ 1) (hn : ν.real univ ≤ 1)
    (hs : ∀ᵐ x ∂μ, x ∈ X) (hx : X ⊆ closedBall 0 R)
    (hy : ∀ᵐ y ∂ν, y ∈ closedBall 0 R) :
    ∫ y, |signal B μ (a^8) y| ∂ν ≤ modulus k D R M * a := by
  have hM := (norm_nonneg B).trans hp.1
  have h₀ := ha.1
  have hr := pow_pos h₀ 8
  have hx' : ∀ᵐ x ∂μ, x ∈ closedBall 0 R := hs.mono (fun _ h ↦ hx h)
  have hi := (signal_int (μ := μ) (ν := ν) B hr).abs
  let b := (1+5*(M*R))*a
  have he : (∫ y, |signal B μ (a^8) y| - b ∂ν) ≤
      D/a * ∫ y, energy B μ (R+2) (a^8) y / a := by
    apply blur (pow_pos h₀ 24) hv (hi.sub (integrable_const _))
      ((energy_int B (R+2) hr).div_const a)
      (fun y ↦ div_nonneg (energy_nn _ _ _ _ _) h₀.le)
    filter_upwards [hy] with y hY z hz
    exact young h₀ (signal_near ha hp.1 hm hx' hR hz)
      (in_hood hY hz (pow_le_one₀ h₀.le ha.2))
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul,integral_div] at he
  have hb : ν.real univ * b ≤ b := mul_le_of_le_one_left (by unfold b; positivity) hn
  have hu' := energy_le hu ha hD (R := R+2) (by positivity) hp hm hs
    (hx.trans (closedBall_subset_closedBall (by linarith)))
  have hc := he.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu' h₀.le) (by positivity))
  refine ((sub_le_iff_le_add.mp hc).trans (add_le_add le_rfl hb)).trans_eq ?_
  unfold b modulus
  field_simp
  ring

end Incidence

end PMix.Fixed
