module

public import IET.HierarchyCovariance
public import IET.HierarchyWeakPast

/-!
# Finite cancellation from a hierarchy with marked returns

The same pair of Laurent polynomials works in every admissible fibre.
The input data are (1) the hierarchy and widths, (2) the past-product
limits for the whole matrix measure and (3) the marked trace covariance
and L¹ recurrence for the density. No limits of Fourier coefficients
of the densities are assumed.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix Filter MeasureTheory
open scoped Topology

variable {Γ ι α : Type*} [AddCommGroup Γ] [Countable Γ] [DecidableEq Γ]
  [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {g : ι → α → ℤ} {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}
  {π : (α → ℤ) →+ Γ} {r : Γ →+ ℝ} {H : ℝ}

/-- A common finite identity for all marked numerical fibres whose
*whole* matrix measure satisfies the strip bound. -/
theorem finite_identity (hp : Widths f p) (hg : ∀ a, 0 < r (π (g a)))
    (hr : Function.Injective r) (hH : 0 ≤ H) :
    ∃ (P : (α → ℤ) → Matrix ι ι ℂ) (q : (α → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ ν : Measure (Phase Γ)) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
        [ν.IsMulLeftInvariant] (θ : Phase (α → ℤ)) (J : Phase Γ → Matrix ι ι ℂ),
        (∀ i j, Integrable (fun χ => J χ i j) μ) →
        (∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H) →
        Marked g f p π r θ ν (densityMatrix μ ν J) →
        ∀ᵐ χ ∂ν,
          (laurent π (twist θ) P χ * densityMatrix μ ν J χ).trace = laurent π (twist θ) q χ := by
  obtain ⟨C,hC,_,hcone,hK,hlim⟩ := hp.forward_data g π r hg
  obtain ⟨P,q,hP,hq,hn,hrel⟩ :=
    matrix_boundary_of_returns π r hr (forwardLimit g f p) H C hH hC hK
  refine ⟨P,q,hP,hq,hn,?_⟩
  intro μ ν _ _ _ θ J hi hstrip M
  have hd : ∀ i j, Integrable (fun χ => densityMatrix μ ν J χ i j) ν :=
    fun i j => integrable_density (ν := ν) (hi i j)
  exact hrel ν (twist θ) (densityMatrix μ ν J) (fun a b => wave_add a b θ) hd
    (densityMatrix_strip r hH hi hstrip) (M.toReturnData hr hd hcone hlim)

/-- The two-sided version, deducing the strip from the backward hierarchy.
The earlier alphabet κ and index group Δ need not be those of the current
forward hierarchy. -/
theorem finite_identity_of_past {β Δ κ : Type*} [AddCommGroup Δ] [Fintype κ] [DecidableEq κ]
    (hp : Widths f p) (hg : ∀ a, 0 < r (π (g a))) (hr : Function.Injective r) (hH : 0 ≤ H) :
    ∃ (P : (α → ℤ) → Matrix ι ι ℂ) (q : (α → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ ν : Measure (Phase Γ)) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
        [ν.IsMulLeftInvariant] (θ : Phase (α → ℤ)) (J : Phase Γ → Matrix ι ι ℂ),
        (∀ i j, Integrable (fun χ => J χ i j) μ) →
        Past β Δ κ r H μ J →
        Marked g f p π r θ ν (densityMatrix μ ν J) →
        ∀ᵐ χ ∂ν,
          (laurent π (twist θ) P χ * densityMatrix μ ν J χ).trace = laurent π (twist θ) q χ := by
  obtain ⟨P,q,hP,hq,hn,hrel⟩ := finite_identity hp hg hr hH
  exact ⟨P,q,hP,hq,hn,fun μ ν _ _ _ θ J hi S => hrel μ ν θ J hi S.strip⟩

/-- Common finite polynomials for a.e. twist z, under weak convergence
over the twist base rather than convergence in individual fibres. The
conclusion applies on whichever of these fibres have marked returns. -/
theorem finite_identity_ae {β Δ κ Z : Type*} [AddCommGroup Δ] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Z] (ρ : Measure Z) (hp : Widths f p) (hg : ∀ a, 0 < r (π (g a)))
    (hr : Function.Injective r) (hH : 0 ≤ H) (μ : Z → Measure (Phase Γ))
    [∀ z, IsFiniteMeasure (μ z)] (ν : Measure (Phase Γ))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (J : Z → Phase Γ → Matrix ι ι ℂ)
    (hi : ∀ᵐ z ∂ρ, ∀ i j, Integrable (fun χ => J z χ i j) (μ z))
    (S : Z → β → Source Δ κ ι r H) (s : ℕ → Finset β) (w : ℕ → β → ℂ)
    (hc : ∀ t i j, Integrable (fun z => matrixCoeff (μ z) (J z) t i j) ρ)
    (hj : ∀ t i j E, MeasurableSet E →
      Tendsto (fun n => ∫ z in E, ∑ a ∈ s n, w n a * (S z a).array t i j ∂ρ)
        atTop (𝓝 (∫ z in E, matrixCoeff (μ z) (J z) t i j ∂ρ))) :
    ∃ (P : (α → ℤ) → Matrix ι ι ℂ) (q : (α → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ᵐ z ∂ρ, ∀ θ : Phase (α → ℤ),
        Marked g f p π r θ ν (densityMatrix (μ z) ν (J z)) →
        ∀ᵐ χ ∂ν, (laurent π (twist θ) P χ * densityMatrix (μ z) ν (J z) χ).trace =
          laurent π (twist θ) q χ := by
  obtain ⟨P,q,hP,hq,hn,hrel⟩ := finite_identity hp hg hr hH
  refine ⟨P,q,hP,hq,hn,?_⟩
  have hs := weak_strip_of_past (fun _ : Z => r) (fun _ => measurable_const)
    H S s w (fun z => matrixCoeff (μ z) (J z)) hc hj
  filter_upwards [hs, hi] with z hz h θ
  exact hrel (μ z) ν θ (J z) h hz

end IET.Hierarchy

end
