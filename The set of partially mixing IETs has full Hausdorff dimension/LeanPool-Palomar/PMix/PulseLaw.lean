module

public import PMix.PulseGrid
public import PMix.SpectralWindow

/-! # The spectral window bound implies the cascade pulse hypothesis -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Window PMix.Wedge MeasureTheory Mixing Real
namespace PMix.Sampling

variable {k : ℕ} {A : Type*} [Fintype A] {H : ℕ → Row k} {τ b ε : ℝ}
    {ν : Measure ℝ} {p K : ℕ} {F : ℝ → ℕ → A → A → ℂ}
    {G V : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {U : G →* (V ≃ₗᵢ[ℂ] V)}
    {γ : ℕ → G} {ξ : RepresentationSpectrum U → ℝ} {f : V}

def lossRate (K : ℕ) (b τ : ℝ) := 2 * (4*b*τ^2/K)
def pulseCost (A : Type*) [Fintype A] (b τ : ℝ) : ℝ :=
  4^(Fintype.card A) * (4 * (16*exp (4*b*τ^2))^2)

theorem pulse_convert (A : Type*) [Fintype A] (K : ℕ) (b τ d R : ℝ) :
    (4:ℝ)^(Fintype.card A) * (4 * (16*1 * (exp (4*b*τ^2 - (4*b*τ^2/K) * d) * R))^2) =
      exp (-lossRate K b τ * d) * (pulseCost A b τ * R^2) := by
  have he : -lossRate K b τ * d = (-(4*b*τ^2/K) * d) + (-(4*b*τ^2/K) * d) := by
    unfold lossRate
    ring
  rw [he,exp_add,sub_eq_add_neg,exp_add,neg_mul,pulseCost]
  ring

def Expands (H : ℕ → Row k) (F : ℝ → ℕ → A → A → ℂ)
    (p : ℕ) (U₀ : ℕ → V ≃ₗᵢ[ℂ] V) (f : V) : Prop :=
  ∀ j ≥ p, ∀ ω : ℝ, ∃ L : FloorExpansion U₀ ω f (F ω j),
    (∀ J, (L.height J : ℝ) ≤ total (H j)) ∧
    ∀ x : ℝ, ∀ J, (∑ v ∈ L.occ J, phase (x*v)) =
      (L.height J : ℂ) * F x j J L.initial / L.initialHeight

theorem pulse_law [IsFiniteMeasure ν] (hx : Measurable ξ)
    (hturn : ∀ z, ∀ j : ℕ, spectralCoefficient U (γ j) z = phase (ξ z * j))
    (hν : ν ≤ (vectorSpectralMeasure U f).map ξ)
    (hs : ∀ j ≥ p, 0 < total (H j))
    (he : Expands H F p (fun j ↦ U (γ j)) f)
    (hf : ∀ x : ℝ, Factors (F x) (Cascade.fault H ε x) p K x τ b) :
    LocalPulse ν H F p ε (lossRate K b τ) (pulseCost A b τ) := by
  intro s h j hj d R hR E hm hd hw hr
  have hp := hs j (h.trans hj)
  rcases E.eq_empty_or_nonempty with rfl|⟨ω,hω⟩
  · rw [measureReal_empty]
    unfold pulseCost
    positivity
  obtain ⟨L,hh,ho⟩ := he j (h.trans hj) ω
  have ha : ν.real E ≤ (vectorSpectralMeasure U f).real (ξ ⁻¹' E) := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply hx hm]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hν E)
  rw [← pulse_convert]
  refine ha.trans (spectral_window (bad:=Cascade.fault H ε) (ν:=ξ) (F:=F)
    L (hx hm) (fun z _ ↦ hturn z) (fun z _ ↦ ho (ξ z)) ?_ hp le_rfl
    (fun J ↦ by simpa using hh J) h hj (fun z _ ↦ hf (ξ z)) (fun z hz ↦ hw _ hz)
    hR (fun z hz ↦ hr _ hz))
  intro z hz
  rw [← one_div,le_div_iff₀ hp]
  exact (hd _ hz ω hω).le

end PMix.Sampling
