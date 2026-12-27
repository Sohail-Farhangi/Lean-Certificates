module
public import Revision.ZMBasic

/-! If a continuous linear contraction of norm below one acts as multiplication on an invariant space containing constants, its multiplier is essentially bounded. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
abbrev E (μ : Measure Ω) := Lp ℝ 2 μ

theorem witness_bound (v : ℕ → E μ) (f : Ω → ℝ)
    (he : ∀ n : ℕ, ∀ᵐ a ∂μ, v n a = (f a)^n)
    (ht : Tendsto v atTop (𝓝 0)) : ∀ᵐ a ∂μ, ‖f a‖ ≤ 1 := by
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hk,ae_all_iff.mpr he,Lp.coeFn_zero ℝ 2 μ] with a ha h' h0
  rw [h0,Pi.zero_apply] at ha
  obtain ⟨n,hn⟩ := (ha.norm.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖ < 1 by simp))).exists
  change ‖v (k n) a‖ < 1 at hn
  rw [h',norm_pow] at hn
  exact le_of_not_gt fun h => hn.not_ge (one_le_pow₀ h.le)

theorem contract (v : ℕ → E μ) (h : ∀ n, ‖v (n+1)‖ ≤ (1/2:ℝ)*‖v n‖) :
    Tendsto v atTop (𝓝 0) := by
  have he (n : ℕ) : ‖v n‖ ≤ (1/2:ℝ)^n * ‖v 0‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (h n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_const ‖v 0‖
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) he ht
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
