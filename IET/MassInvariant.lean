module

public import IET.MassGauge
public import IET.Recurrence
public import IET.Hierarchy

/-! # The fibrewise normalizing scalar is invariant

A short argument avoids multiplying measure convolutions. At frequency
zero the same finite-box estimate works along the entire forward orbit,
not just the marked returns. Hence c(Sⁿz) converges. Recurrence of c
at z and at Sz identifies both values with the same limit.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory Set
open scoped Topology Matrix

variable {Z : Type*} [MeasurableSpace Z] {η : Measure Z} [IsFiniteMeasure η]
  {S : Z → Z} {c : Z → ℂ}

theorem invariant_of_converges (hS : MeasurePreserving S η η) (hc : AEMeasurable c η)
    (h : ∀ᵐ z ∂η, ∃ a, Tendsto (fun n : ℕ => c (S^[n] z)) atTop (𝓝 a)) :
    ∀ᵐ z ∂η, c (S z) = c z := by
  have he : ∀ᵐ z ∂η, ∀ n : ℕ, c (S^[n] z) = hc.mk c (S^[n] z) :=
    ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae hc.ae_eq_mk
  have hr : ∀ᵐ z ∂η, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n => c (S^[l n] z)) atTop (𝓝 (c z)) := by
    filter_upwards [he, return_times hS hc.measurable_mk] with z hz hr
    obtain ⟨l, hl, ht⟩ := hr
    refine ⟨l, hl, ?_⟩
    have hz₀ : c z = hc.mk c z := hz 0
    simpa only [hz, hz₀] using ht
  filter_upwards [h, hr, hS.quasiMeasurePreserving.ae hr] with z hz h₀ h₁
  obtain ⟨a, ha⟩ := hz
  obtain ⟨l, hl, h₀⟩ := h₀
  obtain ⟨k, hk, h₁⟩ := h₁
  have he₀ : c z = a := tendsto_nhds_unique h₀ (ha.comp hl.tendsto_atTop)
  have he₁ : c (S z) = a := by
    apply tendsto_nhds_unique h₁
    exact (ha.comp (tendsto_add_atTop_nat 1)).comp hk.tendsto_atTop
  exact he₁.trans he₀.symm

variable {Γ α ι : Type*} [AddCommGroup Γ] [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] {m : Measure (Phase Γ)}
  {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}

/-- At frequency zero any measure-preserving transport suffices.
No choice of nearby return times is needed. -/
theorem terminal_mass_converges (g : ι → α → ℤ) (π : (α → ℤ) →+ Γ)
    (θ : Phase (α → ℤ)) (r : Γ →+ ℝ)
    (hp : Widths f p) (hg : ∀ i, 0 < r (π (g i)))
    (J : Phase Γ → Matrix ι ι ℂ) (hi : ∀ i j, Integrable (fun χ => J χ i j) m)
    {H : ℝ} (hs : ∀ v, matrixCoeff m J v ≠ 0 → |r v| ≤ H)
    (F : ℕ → Phase Γ → ℂ) (hF : ∀ n, Integrable (F n) m)
    (φ : ℕ → Phase Γ → Phase Γ) (hφ : ∀ n, MeasurePreserving (φ n) m m)
    (ht : ∀ n, ∀ᵐ χ ∂m, (gram π θ χ g (towerWords f n) (p n) * J χ).trace =
      F n (φ n χ)) :
    ∃ a, Tendsto (fun n => ∫ χ, F n χ ∂m) atTop (𝓝 a) := by
  obtain ⟨C, hC, hfin, hcone, hK, hlim⟩ := hp.forward_data g π r hg
  have hc := trace_convolution_limit π r (forwardLimit g f p) (approximant g f p)
    (matrixCoeff m J) hC hK hcone hs hlim (twist θ) 0
  refine ⟨_, hc.congr' (.of_forall fun n => ?_)⟩
  have he := affine_trace π (twist θ) _ (hfin n) J hi (F n) (hF n) (φ n) (hφ n)
    (by simpa only [laurent_approximant] using ht n) 0 0 1
    (fun χ => by simp [wave_zero])
  simpa only [one_mul, coefficient, neg_zero, wave_zero, mul_one] using he

end IET.Mass
end
