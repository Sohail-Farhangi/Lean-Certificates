module
public import Covers.Blend

/-! Continuity of the normalization on its constrained domain, with the zero-mass convention. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

def alter (z : ℍ) (w : ℝ) := (Real.sqrt w / ‖z‖) • z

theorem alter_sq {z : ℍ} {w : ℝ} (hw : 0 ≤ w) (h : w ≤ 2*‖z‖^2) :
    ‖alter z w‖^2 = w := by
  by_cases hz : ‖z‖ = 0
  · rw [hz] at h
    have he : w = 0 := by nlinarith
    simp [alter,he]
  rw [alter,sq_smul,div_pow,Real.sq_sqrt hw,div_mul_cancel₀ _ (pow_ne_zero _ hz)]

theorem alter_turn (m : Iris.Order) (a : ℤ) (z : ℍ) (w : ℝ) :
    alter (R m a z) w = R m a (alter z w) := by
  have he : ‖R m a z‖ = ‖z‖ := by rw [R,norm_mul,Spin.norm,one_mul]
  rw [alter,he,alter,R_smul]

theorem alter_cont {X : Type} [TopologicalSpace X] {z : X → ℍ} {w : X → ℝ}
    (hz : Continuous z) (hw : Continuous w) (hn : ∀ x, 0 ≤ w x)
    (hb : ∀ x, w x ≤ 2*‖z x‖^2) : Continuous (fun x => alter (z x) (w x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : ‖z x‖ = 0
  · have he : alter (z x) (w x) = 0 := by simp [alter,h]
    have hh : w x = 0 := by nlinarith [hn x,hb x]

    change Tendsto (fun y => alter (z y) (w y)) (𝓝 x) (𝓝 (alter (z x) (w x)))
    rw [he,tendsto_zero_iff_norm_tendsto_zero]
    have ht (y : X) : ‖alter (z y) (w y)‖ = Real.sqrt (w y) := by
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (alter_sq (hn y) (hb y)))
    simp only [ht]
    simpa only [hh,Real.sqrt_zero] using hw.sqrt.tendsto x
  exact (hw.sqrt.continuousAt.div hz.norm.continuousAt h).smul hz.continuousAt

end Katznelson.Answer
end
