module

public import IET.Local
public import IET.ClockChart

/-!
# Actual height laws and the lower bound on all future prefixes

Here the input is a sequence of integer heights, not an assumed family
of limiting moments. The phase measure in the conclusion is on the
fixed original lattice, so different states can be integrated together.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory IET.Boundary IET.Clock IET.Hierarchy IET.Prefix Mixing
open scoped InnerProductSpace Topology ComplexConjugate

variable {X Y G ι : Type*} [AddCommGroup G]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ω : Measure Y}
  {T : X → X} {S : Y → Y}
  {B : ι → Set Y} {u : ℕ → Tower μ ω}

theorem moments_of_weak_law {σ : Measure Frequency} [IsProbabilityMeasure σ]
    {h : ℕ → G →+ ℤ} {ρ : ProbabilityMeasure (Phase G)}
    (hρ : Tendsto (fun n => prelaw σ (h n)) atTop (𝓝 ρ)) :
    HasMoments σ h (AddMonoidHom.id G) (ρ : Measure (Phase G)) := by
  intro a
  have h₁ := ((continuous_apply a).comp (transform_continuous (G := G))).tendsto ρ
  have h₂ := h₁.comp hρ
  simp only [Function.comp_def, prelaw_moment] at h₂
  exact h₂

variable [DecidableEq ι] [Fintype ι] [Countable G]
  [IsFiniteMeasure μ] [IsFiniteMeasure ω]
  [MetricSpace X] [BorelSpace X] [WeaklyLocallyCompactSpace X] [μ.Regular]
  [MetricSpace Y] [BorelSpace Y] [WeaklyLocallyCompactSpace Y] [ω.Regular]
  {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
  {word : ℕ → ι → List ι} {b : ℕ → ℝ}

/-- Any weak limit of the genuine height laws carries the full collection
of adjoint preimages. This version does not need a splitting or any
spectral decay: weak convergence itself is enough. -/
theorem preimages_of_weak_law (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = IET.pull hT) (hf : FullSupport T f)
    (hS : MeasurePreserving S ω ω) (hs : Function.Surjective (IET.pull hS))
    (hB : ∀ i, MeasurableSet (B i))
    (h : ℕ → G →+ ℤ) (g : ι → G)
    (chart : Charts T S ω B u (fun n i => h n (g i)))
    (i₀ : ι) (v : Witness T u (B i₀))
    (F : ∀ n, Floors ω S B (word n))
    (hb : ∀ n, 0 ≤ b n) (hm : ∀ n, b n * ∑ j, ω.real ((F n).level j 0) ≤ 1)
    (hn : ‖f‖ = 1) (ρ : ProbabilityMeasure (Phase G))
    (hρ : letI := vector_probability U f hn
          Tendsto (fun n => prelaw (dualVectorSpectralMeasure (action U) f) (h n)) atTop (𝓝 ρ)) :
    let ν := (ρ : Measure (Phase G))
    ∃ (C : ℝ) (k : ι → Lp ℂ 2 ν) (kn : ℕ → ι → Lp ℂ 2 ν), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ χ ∂ν, ∀ i, k i χ =
        ∑ j, conj (matrix g (twist χ) (word n) j i) * kn n j χ) ∧
      (∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C) := by
  let _ := vector_probability U f hn
  exact adjoint_data hT hU hf hS hs hB h (AddMonoidHom.id G) Function.surjective_id
    (moments_of_weak_law hρ) g chart i₀ v F hb hm

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- Starting with an orbit vector, integer clocks and tower geometry,
obtain a *single* adapted frame, a weak limit and the uniform lower
bound on first moments. -/
theorem clock_mass [Module.Finite ℤ G] (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = IET.pull hT) (hf : FullSupport T f)
    (hS : MeasurePreserving S ω ω) (hs : Function.Surjective (IET.pull hS))
    (hB : ∀ i, MeasurableSet (B i))
    (h : ℕ → G →+ ℤ) (g : ι → G)
    (chart : Charts T S ω B u (fun n i => h n (g i)))
    (i₀ : ι) (v : Witness T u (B i₀))
    (F : ∀ n, Floors ω S B (word n))
    (hb : ∀ n, 0 < b n) (hm : ∀ n, b n * ∑ j, ω.real ((F n).level j 0) ≤ 1)
    {z : ι → ℝ} {w : ℕ → ι → ℝ} {δ : ℝ}
    (hz : ∀ i, 0 < z i) (hδ : 0 < δ) (hw : ∀ n i j, δ * z i ≤ w n j)
    (r : G →+ ℝ) (sc : Scales h r) (hn : ‖f‖ = 1)
    (hdec : Tendsto (fun n : ℕ => ⟪f,(U.toLinearIsometry ^ n) f⟫_ℂ) atTop (𝓝 0)) :
    let σ := dualVectorSpectralMeasure (action U) f
    letI := vector_probability U f hn
    ∃ α : ℕ → ℕ, StrictMono α ∧ Dichotomy (h ∘ α) ∧
      ∃ (s : Scales (h ∘ α) r) (ν : Measure (Phase (Full (h ∘ α)))) (_ : IsProbabilityMeasure ν),
        HasMoments σ (h ∘ α) (fullMap (h ∘ α)) ν ∧ Nonempty (Frame s ν) ∧
        Tendsto (fun n => prelaw σ (h (α n))) atTop
          (𝓝 (⟨ν.map (Clock.pull (fullMap (h ∘ α))),inferInstance⟩ : ProbabilityMeasure (Phase G))) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤
          ∫ χ, Mass.size (matrix g (twist χ) (word n)) (w n) z (b n)
            ∂ν.map (Clock.pull (fullMap (h ∘ α))) := by
  let _ := vector_probability U f hn
  obtain ⟨α,hα,d,s,ν,hν,m,frame,hl,_⟩ := Clock.realize U f h r sc hn hdec
  refine ⟨α,hα,d,s,ν,hν,m,frame,hl,?_⟩
  let _ := hν
  exact phase_mass (ν := ν.map (Clock.pull (fullMap (h ∘ α)))) hT hU hf hS hs hB (h ∘ α) (AddMonoidHom.id G) Function.surjective_id
    (moments_of_weak_law hl) g (chart.subseq hα) i₀ (v.subseq hα) F hb hm hz hδ hw

end IET.Local

end
