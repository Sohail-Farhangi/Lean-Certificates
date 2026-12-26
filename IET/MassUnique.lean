module

public import IET.MassAC
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Uniqueness of the absolutely continuous component -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ ρ : Measure X} {l : Filter ℕ} {g : ℕ → X → ℂ} {j k : X → ℂ}

/-- A density bounded on all continuous tests by a mutually singular
measure must vanish. Approximate measurable indicators in the L¹ norm
of the sum of this measure and the absolute-value density measure. -/
theorem ae_zero_of_singular_bound [TopologicalSpace.MetrizableSpace X]
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (hj : Integrable j μ) (hs : ρ ⟂ₘ μ)
    (hb : ∀ φ : X →ᵇ ℂ, ‖∫ x, φ x * j x ∂μ‖ ≤ ∫ x, ‖φ x‖ ∂ρ) : j =ᵐ[μ] 0 := by
  obtain ⟨u, hu, hρ, hμ⟩ := hs
  have hnn : 0 ≤ᵐ[μ] (fun x => ‖j x‖) := .of_forall fun _ => norm_nonneg _
  let ν : FiniteMeasure X := ofDensity hj.norm hnn
  apply hj.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  let f := (s ∩ u).indicator (fun _ => (1 : ℂ))
  have hfi : Integrable f (ρ + (ν : Measure X)) := (integrable_const _).indicator (hs.inter hu)
  have he : (fun x => f x * j x) =ᵐ[μ] s.indicator j := by
    have hm : ∀ᵐ x ∂μ, x ∈ u := ae_iff.mpr hμ
    filter_upwards [hm] with x hx
    by_cases h : x ∈ s <;> simp [f, hx, h]
  have hf : Integrable (fun x => f x * j x) μ := (hj.indicator hs).congr he.symm
  rw [← integral_indicator hs, ← integral_congr_ae he]
  apply norm_eq_zero.mp
  by_contra hz
  let A := ‖∫ x, f x * j x ∂μ‖
  have ha : 0 < A := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  obtain ⟨φ, hφ, hi⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos ha)
  have hd : Integrable (fun x => ‖f x - φ x‖) (ρ + (ν : Measure X)) := (hfi.sub hi).norm
  rw [integral_add_measure hd.left_of_add_measure hd.right_of_add_measure] at hφ
  have hρ' : (∫ x, ‖f x - φ x‖ ∂ρ) = ∫ x, ‖φ x‖ ∂ρ := by
    have hm : ∀ᵐ x ∂ρ, x ∉ u := by simpa [ae_iff] using hρ
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    simp [f, hx]
  unfold ν at hφ
  rw [hρ', ofDensity_integral] at hφ
  have ha' : A ≤ (∫ x, ‖φ x‖ ∂ρ) + ∫ x, ‖f x - φ x‖ * ‖j x‖ ∂μ := by
    unfold A
    have hd' := norm_add_le (∫ x, φ x * j x ∂μ)
      ((∫ x, f x * j x ∂μ) - ∫ x, φ x * j x ∂μ)
    rw [add_comm (∫ x, φ x * j x ∂μ), sub_add_cancel, ← integral_sub hf (integrable_mul_test hj φ)] at hd'
    refine hd'.trans (add_le_add (hb φ) ?_)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [← sub_mul, norm_mul]
  exact (half_lt_self ha).not_ge (ha'.trans hφ)

/-- The weak limits of all continuous tests determine the density uniquely. -/
theorem AC.unique [TopologicalSpace.MetrizableSpace X] [IsFiniteMeasure μ] [l.NeBot]
    (hj : AC μ l g j) (hk : AC μ l g k) : j =ᵐ[μ] k := by
  have hd := hj.sub hk
  obtain ⟨ρ, hr, hs, hc⟩ := hd.control
  have h : (fun x => j x - k x) =ᵐ[μ] 0 := by
    apply ae_zero_of_singular_bound hd.density hs
    intro φ
    obtain ⟨z, hz, hb⟩ := hc φ
    simp only [sub_self, mul_zero, integral_zero] at hz
    have he : z = 0 := tendsto_nhds_unique hz tendsto_const_nhds
    simpa [he] using hb
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp hx

end IET.Mass
end
