module

public import PCoeff.IncidenceCover

/-! # Integrated correlation estimate in one variable -/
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


theorem cover_estimate [IsFiniteMeasure μ] (h : Density μ (D/a) (a^8))
    (ha : a ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hp : Cross f g M) (hm : μ.real univ ≤ 1) (hc : 0 ≤ C) :
    ∫ z, cover R a C f g z ∂μ ≤ (C + 3 * C * D * doubleCost k R M) * a^3 := by
  have h₁ := ha.1
  have hw {n : ℕ} := close_cost h ha hD hR hp (n := n)
  have hb : μ.real univ * (C*a^4) ≤ C*a^3 :=
    (mul_le_of_le_one_left (by positivity) hm).trans
      (mul_le_mul_of_nonneg_left (power_le ha (by decide)) hc)
  rw [cover_eval]
  refine (add_le_add (add_le_add (add_le_add hb
    (mul_le_mul_of_nonneg_right (hw (n := 2) (by decide)) hc))
      (mul_le_mul_of_nonneg_right (hw (n := 4) (by decide)) (by positivity)))
        (mul_le_mul_of_nonneg_right (hw (n := 6) (by decide)) (by positivity))).trans_eq ?_
  field_simp
  ring

def averageCost (k : ℕ) (D R M : ℝ) :=
  let C := max (gain k R M) (crude k R M)
  C + 3 * C * D * doubleCost k R M

theorem average_le [IsFiniteMeasure μ] (h : Density μ (D/a) (a^8))
    (ha : a ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hp : Axes B x M f g) (hm : μ.real univ ≤ 1)
    (hs : ∀ᵐ z ∂μ, z ∈ closedBall 0 R) :
    ∫ z, |correlation R (a^8) (B x) (B z)| ∂μ ≤ averageCost k D R M * a^3 := by
  have hM := (norm_nonneg _).trans hp.cross.left
  have hc : 0 ≤ max (gain k R M) (crude k R M) :=
    le_max_of_le_right (by unfold crude; positivity)
  refine le_trans ?_ (cover_estimate h ha hD hR hp.cross hm hc)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (cover_int _ _ _ _ _)
  filter_upwards [hs] with z hz
  exact hp.bound hR ha hz hc (le_max_left _ _) (le_max_right _ _)

end Incidence

end PMix.Fixed
