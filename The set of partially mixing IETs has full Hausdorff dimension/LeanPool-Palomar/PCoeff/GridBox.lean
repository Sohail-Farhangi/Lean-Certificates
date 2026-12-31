module

public import PCoeff.GridBalls

/-! # The packed grid lies in the pullback of one ambient ball -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


structure Box (s : Set (Space d)) (H C r : ℝ) where
  inv : Space d →ₗ[ℝ] Space d
  vol : MeasurePreserving inv volume volume
  normal : across s H
  upper : ∀ z, ‖inv z‖ ≤ C*exp r*‖z‖
  base : ∀ x ∈ s, ‖inv x‖ ≤ C*exp (-r)

def size (H C : ℝ) := (2+3*H)*C
def scale (r : ℝ) := exp (-2*r)

theorem size_nn (hH : 1 ≤ H) (hC : 0 < C) : 0 ≤ size H C :=
  mul_nonneg (by linarith) hC.le

theorem scale_pos (r : ℝ) : 0 < scale r := exp_pos _

theorem Box.inside (Q : Box s H C r) (hH : 1 ≤ H) (hC : 0 < C)
    {E : Finset (Space d)} (he : (E : Set _) ⊆ s) :
    (⋃ z, points H (scale r) E z) ⊆ Q.inv ⁻¹' closedBall 0 (size H C * exp (-r)) := by
  intro y hy
  obtain ⟨⟨⟨x,hx⟩,i⟩,hi⟩ := mem_iUnion.mp hy
  have hz : ‖y-radial H (scale r) i • x‖ ≤ scale r := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hi
  have hm := scalars hH (scale_pos r) i
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
  obtain ⟨h₁,h₂⟩ := hm
  have hd : ‖Q.inv (y-radial H (scale r) i • x)‖ ≤ C * exp (-r) := by
    refine (Q.upper _).trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)
    rw [scale,mul_assoc,← exp_add,show r + -2*r = -r by ring]
  rw [map_sub,map_smul] at hd
  refine (norm_le_norm_sub_add _ (radial H (scale r) i • Q.inv x)).trans
    ((add_le_add hd (show ‖radial H (scale r) i • Q.inv x‖ ≤ (1+3*H)*(C*exp (-r)) from ?_)).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)]
    exact mul_le_mul h₂ (Q.base _ (he hx)) (norm_nonneg _) (by linarith)
  unfold size
  exact le_of_eq (by ring)

end Upper

end Radial

end PMix.Fixed
