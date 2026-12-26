module

public import IET.LocalTrack

/-!
# The local operator and uniform adjoint mass for realizable layouts

No asymptotic or finite tower hypotheses on the original system are
needed beyond realization, positive roofs and a live unit vector.
The floor partitions below concern the *future* tower hierarchy only.
-/

@[expose] public section
noncomputable section

namespace IET

open Filter MeasureTheory IET.Compress IET.Boundary IET.Hierarchy IET.Prefix Mixing
open scoped InnerProductSpace Topology ComplexConjugate

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {L : Chart.Layout ι} {r : ι → ℝ} {f : Lp ℂ 2 uniform}
  {h : IntervalModel 0 1 uniform T}

/-- The live-vector condition is preserved by normalization. -/
theorem Live.unit {hT : MeasurePreserving T uniform uniform} (hl : Live hT f) :
    ∃ g : Lp ℂ 2 uniform, Live hT g ∧ ‖g‖ = 1 := by
  have := uniform_prob
  have hf := hl.ne_zero
  let c := (‖f‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hf)
  refine ⟨c • f, ⟨?_,?_⟩,?_⟩
  · simpa only [map_smul, inner_smul_left, inner_smul_right, mul_zero] using
      ((hl.decay.const_mul (conj c)).const_mul c)
  · have he (i : ℕ) := (hT.iterate i).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
    filter_upwards [hl.seen, ae_all_iff.mpr he] with x hx hx'
    obtain ⟨i,hi⟩ := hx
    refine ⟨i,?_⟩
    rw [hx' i, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc hi
  · rw [norm_smul]
    simp [c, hf]

namespace Chart.Track

variable (P : Track T L r) (ho : Ordinary 0 1 T) (hl : Live h.preserves f)
  {word : ℕ → ι → List ι} {b : ℕ → ℝ}

/-- Unit-clock heights on the fixed original alphabet. -/
def basis (i : ι) : ι → ℤ := Pi.single i 1

include P ho hl in
/-- The local-map proposition at any phase law with the spectral moments
of the approximating sequence. -/
theorem local_operator {Δ : Type*} [AddCommGroup Δ] [Countable Δ]
    (π : (ι → ℤ) →+ Δ) (hp : Function.Surjective π)
    {ν : Measure (Phase Δ)} [IsFiniteMeasure ν]
    (m : Clock.HasMoments (dualVectorSpectralMeasure (action h.unitary) f) P.clocks π ν)
    (i₀ : ι) :
    ∃ H : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 uniform,
      (∫ y in L.src i₀, H (Clock.phaseVec ν 0) y ∂uniform) ≠ 0 ∧
      ∀ i p, ∀ᵐ y ∂uniform, y ∈ L.src i →
        H (Clock.phaseShift ν (π (basis i)) p) y = H p (L.map y) := by
  have := uniform_prob
  obtain ⟨H,hn,ht⟩ := Local.tower_local_map h.preserves h.unitary_eq hl.seen L.preserves
    L.src_meas P.clocks π hp m basis (P.charts_clock h ho).some i₀ (P.witness h ho i₀).some
  unfold Local.flag at hn
  rw [L2.inner_indicatorConstLp_one] at hn
  exact ⟨H,hn,ht.on_branch L.onto⟩

include P ho hl in
/-- This form matches the preimage hypothesis of the global mass
calculation exactly. The width inequality has no operator in it. -/
theorem preimages
    (hn : ‖f‖ = 1) (ρ : ProbabilityMeasure (Phase (ι → ℤ)))
    (hρ : letI := Clock.vector_probability h.unitary f hn
          Tendsto (fun n => Clock.prelaw (dualVectorSpectralMeasure (action h.unitary) f)
            (P.clocks n)) atTop (𝓝 ρ))
    (F : ∀ n, Local.Floors uniform L.map L.src (word n))
    (hb : ∀ n, 0 ≤ b n) (hm : ∀ n, b n * ∑ j, uniform.real ((F n).level j 0) ≤ 1) :
    let ν := (ρ : Measure (Phase (ι → ℤ)))
    ∃ (C : ℝ) (k : ι → Lp ℂ 2 ν) (kn : ℕ → ι → Lp ℂ 2 ν), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ χ ∂ν, ∀ i, k i χ =
        ∑ j, conj (matrix basis (twist χ) (word n) j i) * kn n j χ) ∧
      (∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C) := by
  have := uniform_prob
  obtain ⟨i₀⟩ := L.nonempty
  exact Local.preimages_of_weak_law h.preserves h.unitary_eq hl.seen L.preserves L.onto
    L.src_meas P.clocks basis (P.charts_clock h ho).some i₀ (P.witness h ho i₀).some F hb hm hn ρ hρ

variable [MeasurableSpace Circle] [BorelSpace Circle]

include P ho hl in
/-- A single subsequence of the integer clocks works for every future
depth. The phase laws are expressed on the alphabet torus. -/
theorem mass
    (hn : ‖f‖ = 1) (F : ∀ n, Local.Floors uniform L.map L.src (word n))
    (hb : ∀ n, 0 < b n) (hm : ∀ n, b n * ∑ j, uniform.real ((F n).level j 0) ≤ 1)
    {w : ℕ → ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hw : ∀ n i j, δ * L.w i ≤ w n j) :
    let σ := dualVectorSpectralMeasure (action h.unitary) f
    letI := Clock.vector_probability h.unitary f hn
    ∃ α : ℕ → ℕ, StrictMono α ∧ Clock.Dichotomy (P.clocks ∘ α) ∧
      ∃ (s : Clock.Scales (P.clocks ∘ α) (Clock.roof r))
        (ν : Measure (Phase (Clock.Full (P.clocks ∘ α)))) (_ : IsProbabilityMeasure ν),
        Clock.HasMoments σ (P.clocks ∘ α) (Clock.fullMap (P.clocks ∘ α)) ν ∧
        Nonempty (Clock.Frame s ν) ∧
        Tendsto (fun n => Clock.prelaw σ (P.clocks (α n))) atTop
          (𝓝 (⟨ν.map (Clock.pull (Clock.fullMap (P.clocks ∘ α))),inferInstance⟩ :
            ProbabilityMeasure (Phase (ι → ℤ)))) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤
          ∫ χ, Mass.size (matrix basis (twist χ) (word n)) (w n) L.w (b n)
            ∂ν.map (Clock.pull (Clock.fullMap (P.clocks ∘ α))) := by
  have := uniform_prob
  obtain ⟨i₀⟩ := L.nonempty
  exact Local.clock_mass h.preserves h.unitary_eq hl.seen L.preserves L.onto L.src_meas
    P.clocks basis (P.charts_clock h ho).some i₀ (P.witness h ho i₀).some F hb hm
    L.pos hδ hw _ P.scales hn (by rw [h.unitary_eq]; exact hl.decay)

end Chart.Track

end IET

end
