module

public import IET.Recurrence
public import Mathlib.MeasureTheory.Integral.Prod

/-! # L¹ recurrence directly from integrability on the product

Rather than selecting a measurable function into L¹, record distances
to a countable dense sequence. The triangle inequality recovers L¹
recurrence from recurrence of those scalar observables.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Hierarchy Filter MeasureTheory Set TopologicalSpace
open scoped Topology

theorem tendsto_of_dense_dist {E : Type*} [MetricSpace E] {f : ℕ → E} {a : E}
    {v : ℕ → E} (hv : DenseRange v)
    (h : ∀ j, Tendsto (fun n => dist (f n) (v j)) atTop (𝓝 (dist a (v j)))) :
    Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hv a (ε / 2) (half_pos hε)
  filter_upwards [(h j).eventually (gt_mem_nhds hj)] with n hn
  refine (dist_triangle (f n) (v j) a).trans_lt ?_
  rw [dist_comm (v j)]
  linarith

variable {Z X Γ : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Countable Γ]
  {η : Measure Z} [IsFiniteMeasure η] {m : Measure X} [IsFiniteMeasure m]
  [MeasureTheory.IsSeparable m] {S : Z → Z}

theorem return_integrable (hS : MeasurePreserving S η η)
    {r : Z → Γ → ℝ} (hr : Measurable r)
    {F : Z × X → ℂ} (hF : Integrable F (η.prod m)) :
    ∀ᵐ z ∂η, ∃ l : ℕ → ℕ, StrictMono l ∧
      (∀ t, Tendsto (fun n => r (S^[l n] z) t) atTop (𝓝 (r z t))) ∧
      Tendsto (fun n => ∫ x, ‖F (S^[l n] z, x) - F (z, x)‖ ∂m) atTop (𝓝 0) := by
  classical
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let _ : SecondCountableTopology (Lp ℂ 1 m) := by infer_instance
  let v := denseSeq (Lp ℂ 1 m)
  have hv : DenseRange v := denseRange_denseSeq _
  let G (z : Z) : Lp ℂ 1 m := if h : Integrable (fun x => F (z, x)) m
    then h.toL1 _ else 0
  have hg : ∀ᵐ z ∂η, ∀ᵐ x ∂m, G z x = F (z, x) := by
    filter_upwards [hF.prod_right_ae] with z hz
    simp only [G, dite_eq_left hz]
    exact hz.coeFn_toL1
  have hdist (a b : Lp ℂ 1 m) :
      dist a b = ∫ x, ‖a x - b x‖ ∂m := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((Lp.coeFn_sub a b).mono fun _ hz => congrArg norm hz)
  have hm (j : ℕ) : AEMeasurable (fun z => dist (G z) (v j)) η := by
    have hi : Integrable (fun p : Z × X => F p - v j p.2) (η.prod m) :=
      hF.sub ((L1.integrable_coeFn (v j)).comp_snd η)
    apply hi.norm.integral_prod_left.aemeasurable.congr
    filter_upwards [hg] with z hz
    rw [hdist]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  let d (z : Z) (j : ℕ) := (hm j).mk _ z
  have hd : Measurable d := Measurable.of_eval fun j => (hm j).measurable_mk
  have hd' : ∀ᵐ z ∂η, ∀ j, dist (G z) (v j) = d z j :=
    ae_all_iff.mpr fun j => (hm j).ae_eq_mk
  have hgood : ∀ᵐ z ∂η, ∀ n : ℕ,
      (∀ᵐ x ∂m, G (S^[n] z) x = F (S^[n] z, x)) ∧
      (∀ j, dist (G (S^[n] z)) (v j) = d (S^[n] z) j) :=
    ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae (hg.and hd')
  filter_upwards [hgood, return_times hS (hr.prodMk hd)] with z hz hret
  obtain ⟨l, hl, ht⟩ := hret
  have h₁ : Tendsto (fun n => r (S^[l n] z)) atTop (𝓝 (r z)) :=
    (continuous_fst.tendsto _).comp ht
  have h₂ : Tendsto (fun n => d (S^[l n] z)) atTop (𝓝 (d z)) :=
    (continuous_snd.tendsto _).comp ht
  refine ⟨l, hl, tendsto_pi_nhds.mp h₁, ?_⟩
  have h₃ : Tendsto (fun n => G (S^[l n] z)) atTop (𝓝 (G z)) := by
    apply tendsto_of_dense_dist hv
    intro j
    have he : dist (G z) (v j) = d z j := (hz 0).2 j
    rw [he]
    exact (tendsto_pi_nhds.mp h₂ j).congr' (.of_forall fun n => ((hz (l n)).2 j).symm)
  refine (tendsto_iff_dist_tendsto_zero.mp h₃).congr' (.of_forall fun n => ?_)
  rw [hdist]
  apply integral_congr_ae
  have hz₀ : ∀ᵐ x ∂m, G z x = F (z, x) := (hz 0).1
  filter_upwards [hz₀, (hz (l n)).1] with x hx hy
  rw [hx, hy]

end IET.Mass
end
