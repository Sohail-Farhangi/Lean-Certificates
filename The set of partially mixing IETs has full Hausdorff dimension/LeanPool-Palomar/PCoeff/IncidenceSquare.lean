module

public import PCoeff.IncidenceEnergy

/-! # Mean-square control on the ambient space -/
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


theorem energy_eq [IsFiniteMeasure μ] (B : Kernel k) (R : ℝ) (hr : 0 < r) :
    (∫ y, energy B μ R r y) = ∫ z : Space k × Space k,
      correlation R r (B z.1) (B z.2) ∂μ.prod μ := by
  have he := integral_integral_swap
    (f := fun y z ↦ coupled B R r (y,z)) (coupled_int (μ := μ) B R hr)
  simp only [coupled_inner] at he
  exact he

theorem ac_nn (k : ℕ) (hD : 0 ≤ D) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ averageCost k D R M := by
  unfold averageCost gain crude doubleCost
  dsimp only
  positivity

theorem energy_le [IsFiniteMeasure μ] (h : Density μ (D/a) (a^8))
    (ha : a ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hp : Active B X M) (hm : μ.real univ ≤ 1)
    (hs : ∀ᵐ x ∂μ, x ∈ X) (hx : X ⊆ closedBall 0 R) :
    ∫ y, energy B μ R (a^8) y ≤ averageCost k D R M * a^3 := by
  have hr := pow_pos ha.1 8
  have hM := (norm_nonneg B).trans hp.1
  have hi : Integrable (fun z : Space k × Space k ↦ correlation R (a^8) (B z.1) (B z.2))
      (μ.prod μ) := (coupled_int B R hr).integral_prod_right
  rw [energy_eq _ _ hr,integral_prod _ hi]
  let b := averageCost k D R M * a^3
  have hb : 0 ≤ b := mul_nonneg (ac_nn k hD hR hM) (pow_nonneg ha.1.le _)
  have hu : ∫ _ : Space k, b ∂μ ≤ b := by
    rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hb hm
  refine le_trans ?_ hu
  refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
  filter_upwards [hs] with x hX
  obtain ⟨f,g,hfg⟩ := hp.2 x hX
  exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans
    (average_le h ha hD hR hfg hm (hs.mono fun _ hh ↦ hx hh))

end Incidence

end PMix.Fixed
