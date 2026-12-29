module
public import Revision.TMotion

/-! Small roots in tori; arbitrary products are allowed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

theorem representative (t : Torus) : ∃ r : ℝ, r ∈ Ico (0:ℝ) 1 ∧ (r:Torus) = t := by
  obtain ⟨x,hx⟩ := (show Surjective (fun y : ℝ => (y:Torus)) from
    QuotientAddGroup.mk_surjective) t
  refine ⟨Int.fract x,⟨Int.fract_nonneg x,Int.fract_lt_one x⟩,?_⟩
  have h : ((⌊x⌋:ℝ):Torus) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨⌊x⌋,by simp⟩
  rw [Int.fract,AddCircle.coe_sub,h,sub_zero]
  exact hx

def small (n : ℕ) (x : Torus) : Torus := (((representative x).choose/(n:ℝ) : ℝ):Torus)

theorem n_small {n : ℕ} (hn : 0 < n) (x : Torus) : n • small n x = x := by
  rw [small,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  exact (representative x).choose_spec.2

theorem shrinking (x : ℕ → Torus) : Tendsto (fun n => small n (x n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (representative (x n)).choose/(n:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · exact fun n => div_nonneg (representative _).choose_spec.1.1 (by positivity)
    exact fun n => div_le_div_of_nonneg_right (representative _).choose_spec.1.2.le (by positivity)
  have hc : Continuous (fun r : ℝ => (r:Torus)) := AddCircle.continuous_mk' 1
  have hh : Tendsto (fun n => small n (x n)) atTop (𝓝 ((0:ℝ):Torus)) :=
    (hc.tendsto _).comp he
  rwa [AddCircle.coe_zero] at hh

theorem small_roots {ι : Type} (a b : ι → Torus) {U : Set (ι → Torus)} (hU : U ∈ 𝓝 a) :
    ∃ y ∈ U, ∃ n : ℕ, n • y = b := by
  let x (n : ℕ) (i : ι) := small n (b i - n • a i)
  have hx : Tendsto x atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => shrinking _
  have ha : Tendsto (fun n => a + x n) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=a)).add hx
  obtain ⟨n,h,hn⟩ := ((ha.eventually hU).and (eventually_gt_atTop 0)).exists
  refine ⟨_,h,n,?_⟩
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_add,x,n_small hn,add_sub_cancel]

end Katznelson.Eleven
end
