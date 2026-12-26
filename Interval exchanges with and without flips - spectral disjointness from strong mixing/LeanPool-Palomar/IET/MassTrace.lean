module

public import IET.MassDelta
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Positive mass of the nonzero trace fibres -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary MeasureTheory Filter
open scoped ComplexOrder Matrix

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]
  {μ : Measure X} {J : X → Matrix ι ι ℂ}

theorem trace_integrable (hi : ∀ i j, Integrable (fun x => J x i j) μ) :
    Integrable (fun x => (J x).trace) μ :=
  integrable_finsetSum _ fun i _ => hi i i

theorem trace_positive (hi : ∀ i j, Integrable (fun x => J x i j) μ)
    (hps : ∀ᵐ x ∂μ, (J x).PosSemidef) (hp : 0 < μ {x | J x ≠ 0}) :
    0 < ∫ x, (J x).trace.re ∂μ := by
  have hnn : 0 ≤ᵐ[μ] (fun x => (J x).trace.re) :=
    hps.mono fun _ h => (Complex.nonneg_iff.mp h.trace_nonneg).1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn (trace_integrable hi).re).mp hz.symm
  have hj : ∀ᵐ x ∂μ, J x = 0 := by
    filter_upwards [he, hps] with x hx h
    apply h.trace_eq_zero_iff.mp
    exact Complex.ext hx (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
  exact hp.ne' (ae_iff.mp hj)

variable {Γ : Type*} [AddCommGroup Γ] {η : Measure X} [IsFiniteMeasure η]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m]
  {G : X × Phase Γ → Matrix ι ι ℂ}

/-- The scalar normalizer can be selected as a measurable version. -/
theorem positive_fibres (hi : ∀ i j, Integrable (fun x => G x i j) (η.prod m))
    (hps : ∀ᵐ x ∂η.prod m, (G x).PosSemidef)
    (hp : 0 < η.prod m {x | G x ≠ 0}) :
    ∃ c : X → ℂ, Measurable c ∧ c =ᵐ[η] fibreMass m (fun p => (G p).trace) ∧
      0 < η {x | 0 < (c x).re} := by
  have hf := trace_integrable hi
  let g := fibreMass m (fun p => (G p).trace)
  have hg : Integrable g η := hf.integral_prod_left
  let c := hg.aemeasurable.mk g
  have hc : c =ᵐ[η] g := hg.aemeasurable.ae_eq_mk.symm
  refine ⟨c, hg.aemeasurable.measurable_mk, hc, ?_⟩
  have hpos := trace_positive hi hps hp
  rw [integral_prod _ (show Integrable (fun p => (G p).trace.re) (η.prod m) from hf.re)]
    at hpos
  have he : (∫ z, ∫ χ, (G (z, χ)).trace.re ∂m ∂η) = ∫ z, (c z).re ∂η := by
    apply integral_congr_ae
    filter_upwards [hf.prod_right_ae, hc] with z hz hc'
    rw [hc']
    exact integral_re hz
  rw [he] at hpos
  refine lt_of_le_of_ne bot_le fun hz => ?_
  have hnn : (fun z => (c z).re) ≤ᵐ[η] 0 := by
    rw [EventuallyLE, ae_iff]
    simp only [Pi.zero_apply, not_le]
    exact hz.symm
  exact hpos.not_ge (integral_nonpos_of_ae hnn)

end IET.Mass
end
