module
public import IET.CoefficientRecurrence
public import IET.HierarchyReturns
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Simultaneous L¹ and height returns

The recurrence argument is independent of ergodicity. The torus and clock are
in fixed coordinates; a countable marking selects which coordinates to use.
-/

@[expose] public section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace IET.Hierarchy

variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {S : X → X}

theorem return_times (hS : MeasurePreserving S μ μ)
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopology Y] {y : X → Y} (hy : Measurable y) :
    ∀ᵐ x ∂μ, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n => y (S^[l n] x)) atTop (𝓝 (y x)) := by
  filter_upwards [Coefficient.revisits_ae hS MeasurableSet.univ hy] with x hx
  have hc : MapClusterPt (y x) atTop (fun n : ℕ => y (S^[n] x)) := by
    rw [mapClusterPt_iff_frequently]
    exact fun s hs => (hx 0 (mem_univ _) s hs).mono fun _ hn => hn.2
  exact hc.tendsto_subseq

theorem marked_recurrence (hS : MeasurePreserving S μ μ)
    {Γ Z : Type*} [Countable Γ] [MeasurableSpace Z] {ν : Measure Z} [MeasureTheory.IsSeparable ν]
    [MeasurableSpace (Lp ℂ 1 ν)] [BorelSpace (Lp ℂ 1 ν)]
    {mark : X → ℕ} (hm : Measurable mark)
    {r : X → Γ → ℝ} (hr : Measurable r)
    {F : X → Lp ℂ 1 ν} (hF : Measurable F) :
    ∀ᵐ x ∂μ, ∃ l : ℕ → ℕ, StrictMono l ∧
      (∀ n, mark (S^[l n] x) = mark x) ∧
      (∀ v, Tendsto (fun n => r (S^[l n] x) v) atTop (𝓝 (r x v))) ∧
      Tendsto (fun n => ∫ z, ‖F (S^[l n] x) z - F x z‖ ∂ν) atTop (𝓝 0) := by
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let _ : SecondCountableTopology (Lp ℂ 1 ν) := by infer_instance
  filter_upwards [return_times hS (hm.prodMk (hr.prodMk hF))] with x hx
  obtain ⟨l, hl, hret⟩ := hx
  have hmark : Tendsto (fun n => mark (S^[l n] x)) atTop (𝓝 (mark x)) :=
    (continuous_fst.tendsto (mark x, r x, F x)).comp hret
  have he : ∀ᶠ n in atTop, mark (S^[l n] x) = mark x :=
    hmark.eventually (show ∀ᶠ i in 𝓝 (mark x), i = mark x by simp [nhds_discrete])
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have ht := hret.comp (tendsto_add_atTop_nat N)
  have hrf := (continuous_snd.tendsto (mark x, r x, F x)).comp ht
  have hr' : Tendsto (fun n => r (S^[l (n+N)] x)) atTop (𝓝 (r x)) :=
    (continuous_fst.tendsto (r x, F x)).comp hrf
  refine ⟨fun n => l (n+N), hl.comp (strictMono_id.add_const N),
    fun n => hN _ (Nat.le_add_left N n), tendsto_pi_nhds.1 hr', ?_⟩
  have hs : Tendsto (fun n => F (S^[l (n+N)] x)) atTop (𝓝 (F x)) :=
    (continuous_snd.tendsto (r x, F x)).comp hrf
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hs)
  refine hn.congr' (.of_forall fun n => ?_)
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub _ _).mono fun _ hz => congrArg norm hz)

end IET.Hierarchy
