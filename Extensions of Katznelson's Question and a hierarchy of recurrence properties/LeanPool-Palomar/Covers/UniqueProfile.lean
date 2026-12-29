module
public import Covers.Estimate

/-! Equality of the full laws for a prescribed eventual profile. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}
open Refreshing
set_option synthInstance.maxSize 1024

variable {ν : ProbabilityMeasure D.X}

theorem small_visit (n k : ℕ) {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∃ t ≥ n, ask t = k ∧ Refreshing.tol t < ε ∧ (err t).toReal * M < ε := by
  have h : Tendsto (fun i => (err i).toReal * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,zero_mul] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp err_lim).mul_const M
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((eventually_ge_atTop n).and
    ((tol_lim.eventually (gt_mem_nhds he)).and (h.eventually (gt_mem_nhds he))))
  obtain ⟨t,ht,hk⟩ := repeats k m
  exact ⟨t,(hm t ht).1,hk,(hm t ht).2⟩

theorem unique_profile (hr : NormedTests D.ps D.F)
    (h : B.flow.InvariantLaw μ) (h' : B.flow.InvariantLaw ν)
    {p : S} (hp : Accurate D err p μ) (hp' : Accurate D err p ν) : μ = ν := by
  apply agree_law
  intro k
  let f := obs S k
  let a := ∫ x, f x.val ∂(μ:Measure D.X)
  let b := ∫ x, f x.val ∂(ν:Measure D.X)
  change a = b
  by_contra hne
  let ε := |a-b|/7
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨n,hc⟩ := prefix_bound f he
  obtain ⟨t,ht,hk,hs,he'⟩ := small_visit n k he (2*‖f‖)
  obtain ⟨s,hg⟩ := hr t
  rw [hk] at hg
  have hw : Scrubs (D.F t) s (Refreshing.test D.ps t f) ε :=
    fun z d u v => (hg z d u v).trans hs.le
  have hm := compare_int h hp ht he.le hw hc
  have hn := compare_int h' hp' ht he.le hw hc
  rw [same_deck h h' (D.shared_cont t s f p)] at hm
  let r := ∫ x, D.shared t s f p (D.base x) ∂(ν:Measure D.X)
  change |a-r| ≤ _ at hm
  change |b-r| ≤ _ at hn
  have hu := (abs_sub_le a r b).trans (add_le_add hm ((abs_sub_comm _ _).le.trans hn))
  unfold ε at *
  linarith

theorem classify (hs : IsClosed S) (hr : NormedTests D.ps D.F) : B.Classifies err :=
  ⟨err_lim,fun _ => assignment hs,fun _ h h' hp hp' => unique_profile hr h h' hp hp'⟩

end Katznelson.Eleven.Tempo
end
