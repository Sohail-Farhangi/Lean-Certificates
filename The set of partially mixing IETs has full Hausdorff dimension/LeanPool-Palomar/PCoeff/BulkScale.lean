module

public import PCoeff.Scale

/-! # Regular variation of the first-order scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Return
variable {k : ℕ} {K : ℝ}

theorem dilate (hK : 0 < K) :
    Tendsto (fun u : ℝ ↦ K*u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (show Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul K
  filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hK hu

theorem regular_scale (k : ℕ) (hK : 0 < K) :
    Tendsto (fun u ↦ scale k (K*u) / scale k u) (𝓝[>] (0:ℝ)) (𝓝 (K^(k-1))) := by
  have h : Tendsto (fun u : ℝ ↦ Real.log K / Real.log u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  have ht := ((tendsto_const_nhds (x := 1)).add h).const_mul (K^(k-1))
  rw [add_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  have hl := (Real.log_neg hu.1 hu.2).ne
  have hn := hu.1.ne'
  simp only [scale,one_div,Real.log_inv,Real.log_mul hK.ne' hn,mul_pow]
  field_simp
  ring

end Return
end PMix.Fixed
