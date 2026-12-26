module
public import IET.Saturation
public import IET.OneLetterMetric

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace IET.Live
open OneLetter
noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ → ℝ}
    {f : Lp ℂ 2 μ} {hT : MeasurePreserving T μ μ}

theorem small_returns (hl : Live hT f) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (hret : ∀ (i : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ x ∂μ, x ∈ A n → dist (T^[i * h n] x) x < δ) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
  let U := pull hT
  let S (i : ℕ) := Function.support (f ∘ T^[i])
  have hm (i : ℕ) : Measurable (f ∘ T^[i]) :=
    (Lp.stronglyMeasurable f).measurable.comp (hT.measurable.iterate i)
  have hS : ∀ i, MeasurableSet (S i) := fun i => measurableSet_support (hm i)
  have hr (g : Lp ℂ 2 μ) (i : ℕ) :=
    restriction_error (q := fun n => i * h n) hT hA (hret i) g
  have hzero (i : ℕ) : Tendsto (fun n => μ.real (A n ∩ S i)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => ⟪(U ^ i) f, (U ^ n) ((U ^ i) f)⟫_ℂ)
        atTop (𝓝 0) := by
      refine hl.decay.congr' (Eventually.of_forall fun n => ?_)
      have heq : (U ^ n) ((U ^ i) f) = (U ^ i) ((U ^ n) f) := by
        change ((U ^ n) * (U ^ i)) f = ((U ^ i) * (U ^ n)) f
        rw [← pow_add, ← pow_add, Nat.add_comm]
      change ⟪f, (U ^ n) f⟫_ℂ = ⟪(U ^ i) f, (U ^ n) ((U ^ i) f)⟫_ℂ
      rw [heq, LinearIsometry.inner_map_map]
    exact vanishing_support hA (mass_tendsto_zero hshift hh (fun n => cut μ (hA n))
      (fun n g => norm_cutFn_le (hA n) g) (hr _)) (hm i)
      (iterates_ae hT i f)
  refine (vanishing_iUnion S hS hzero).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg ENNReal.toReal (measure_congr (show A n ∩ (⋃ i, S i) =ᵐ[μ] A n by
    filter_upwards [hl.seen] with x hx
    obtain ⟨i, hi⟩ := hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, mem_iUnion.mpr ⟨i, hi⟩⟩⟩))

theorem aperiodic (hl : Live hT f) : ∀ᵐ x ∂μ, ∀ k : ℕ, 0 < k → T^[k] x ≠ x := by
  apply ae_all_iff.mpr
  intro k
  by_cases hk : 0 < k
  · let A := {x | T^[k] x = x}
    have hA : MeasurableSet A := measurableSet_eq_fun (hT.measurable.iterate k) measurable_id
    have hh : Tendsto (fun n : ℕ => n*k) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
    have hz : Tendsto (fun _ : ℕ => μ.real A) atTop (𝓝 0) := by
      apply hl.small_returns (fun _ => hA) hh
      intro i δ hδ
      refine Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_
      have he : T^[k] x = x := hx
      rw [← Nat.mul_assoc, Nat.mul_comm _ k, Function.iterate_mul, Function.iterate_fixed he, dist_self]
      exact hδ
    have he := tendsto_nhds_unique hz tendsto_const_nhds
    have hz' : μ A = 0 := (measureReal_eq_zero_iff (measure_ne_top μ A)).mp he.symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz'] with x hx using fun _ => hx
  exact .of_forall fun _ h => (hk h).elim

end
end IET.Live
