module
public import Covers.Hub

/-! Continuity across changes of integer representatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hub
open Set Filter Function Topology TopologicalSpace FiniteRotation Spin
open scoped Quaternion

variable {H : Type} [AddCommGroup H] [Fintype H]

omit [Fintype H] in
theorem shared (g : H) (b : Bool) {x y : ℝ} (h : |y-x| ≤ 1/8)
    {E : Type} [Zero E] {f : H → ℝ → E} (h0 : ∀ i, f i 0 = 0) :
    ∃ i, f (slot y b • g) (wt y b) = f i (wt y b) ∧
      f (slot x b • g) (wt x b) = f i (wt x b) := by
  rcases (wt_peak x |>.1 b).1.eq_or_lt with hx|hx
  · exact ⟨_, rfl, by rw [← hx,h0,h0]⟩
  rcases (wt_peak y |>.1 b).1.eq_or_lt with hy|hy
  · exact ⟨slot x b • g,by rw [← hy,h0,h0],rfl⟩
  rw [slot_change (k:=0) hx hy (by simpa using h),add_zero]
  exact ⟨_,rfl,rfl⟩

theorem wt_cont (b : Bool) : Continuous (fun x => wt x b) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε/8,by positivity,fun y h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  have h' := wt_change x y b 0
  rw [Int.cast_zero,sub_zero] at h'
  linarith

theorem cont (g : H) (b : Bool) {E : Type} [Zero E] [MetricSpace E]
    {f : H → ℝ → E} (h0 : ∀ i, f i 0 = 0) (hc : ∀ i, Continuous (f i)) :
    Continuous fun x => f (addr g x b) (level (N H) x b) := by
  let q : ℝ → Torus := fun z => (z:Torus)
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk _
  apply hq.continuous_iff.mpr
  have aux : Continuous (fun x : ℝ => f (slot x b • g) (wt x b)) := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
    intro ε he
    have hh : ∀ᶠ y in 𝓝 x, ∀ i, dist (f i (wt y b)) (f i (wt x b)) < ε :=
      eventually_all.mpr fun i =>
        ((hc i).comp (wt_cont b)).continuousAt.eventually (Metric.ball_mem_nhds _ he)
    obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp hh
    refine ⟨min δ (1/8),lt_min hd (by norm_num),fun {y} hy => ?_⟩
    obtain ⟨i,hi,hj⟩ := shared g b (by rw [← Real.dist_eq]; exact (lt_min_iff.mp hy).2.le :
      |y-x| ≤ 1/8) h0
    rw [hi,hj]
    exact hδ (lt_min_iff.mp hy).1 i
  apply (aux.comp (continuous_id.mul (continuous_const (y:=(N H : ℝ))))).congr
  intro x
  obtain ⟨h,k⟩ := lives g (z:=x) rfl b
  exact (congrArg₂ (fun i r => f i r) h k).symm

end Katznelson.Hub
end
