module

public import PMix.StationaryThin

/-! # From zero mass to a uniform nonconcentration threshold -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace PMix.Window

variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem eventually_full {s : ℕ → Set X}
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n)
    {c : ℝ} (hc : c < 1) : ∃ n, c < μ.real (s n) := by
  let t (n : ℕ) := {x | ∀ m ≥ n, x ∈ s m}
  have ht : Monotone t := fun _ _ hab _ ha m hm ↦ ha m (hab.trans hm)
  have he : (⋃ n, t n) =ᵐ[μ] Set.univ := by
    filter_upwards [h] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 hx
    exact propext ⟨fun _ ↦ trivial,fun _ ↦ mem_iUnion.mpr ⟨n,hn⟩⟩
  have hh := tendsto_measure_iUnion_atTop (μ := μ) ht
  rw [measure_congr he,measure_univ] at hh
  have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hh
  rw [ENNReal.toReal_one] at h'
  obtain ⟨n,hn⟩ := (h'.eventually (lt_mem_nhds hc)).exists
  exact ⟨n,lt_of_lt_of_le hn (measureReal_mono (s₁ := t n) (fun _ hx ↦ hx n le_rfl))⟩

theorem uniform_nonzero [MetricSpace Y] {K : Set Y} (hK : IsCompact K)
    (f : Y → X → ℝ) (hf : ∀ x, Continuous (fun y ↦ f y x))
    (hn : ∀ y ∈ K, μ {x | f y x = 0} = 0) {c : ℝ} (hc : c < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, c < μ.real {x | ε ≤ |f y x|} := by
  by_contra! he
  have hb (n : ℕ) := he (1 / ((n:ℝ)+1)) (by positivity)
  choose y hy hy' using hb
  obtain ⟨z,hz,φ,hφ,ht⟩ := hK.tendsto_subseq hy
  have ha : ∀ᵐ x ∂μ, f z x ≠ 0 := ae_iff.mpr (by simpa using hn z hz)
  have hv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ {x | 1 / ((φ n:ℝ)+1) ≤ |f (y (φ n)) x|} := by
    filter_upwards [ha] with x hx
    have hu : Tendsto (fun n ↦ 1 / ((φ n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hl := ((hf x).continuousAt.tendsto.comp ht).abs
    obtain ⟨r,hr,hr'⟩ := exists_between (abs_pos.mpr hx)
    filter_upwards [hu.eventually (gt_mem_nhds hr),hl.eventually (lt_mem_nhds hr')] with n h₁ h₂
    exact h₁.le.trans h₂.le
  obtain ⟨n,hn⟩ := eventually_full hv hc
  exact hn.not_ge (hy' (φ n))

end PMix.Window
