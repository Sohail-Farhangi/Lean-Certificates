module

public import IET.MassGlobal
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Compactness of positive density measures

Keep the ultrafilter fixed so that limits for any number of positive
scalar entries can later be combined by linearity.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Finite measure attached to a real nonnegative integrable density. -/
def ofDensity {g : X → ℝ} (h : Integrable g μ) (hp : 0 ≤ᵐ[μ] g) : FiniteMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (g x)),
    isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable hp).mpr h)⟩

theorem ofDensity_integral {g : X → ℝ} (h : Integrable g μ) (hp : 0 ≤ᵐ[μ] g) (φ : X → ℝ) :
    (∫ x, φ x ∂(ofDensity h hp : Measure X)) = ∫ x, φ x * g x ∂μ := by
  refine (integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) φ).trans ?_
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

theorem ofDensity_mass {g : X → ℝ} (h : Integrable g μ) (hp : 0 ≤ᵐ[μ] g) :
    ((ofDensity h hp).mass : ℝ) = ∫ x, g x ∂μ := by
  have he := ofDensity_integral h hp (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at he
  exact he

variable [TopologicalSpace X] [BorelSpace X]

/-- Weak convergence of real densities tested against all bounded
continuous functions, with an arbitrary filter of indices. -/
def Converges (μ : Measure X) (g : ℕ → X → ℝ) (l : Filter ℕ) (ν : Measure X) : Prop :=
  ∀ φ : X →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x * g n x ∂μ) l (𝓝 (∫ x, φ x ∂ν))

/-- A common ultrafilter gives weak limits simultaneously for every
sequence of positive densities of bounded mass. -/
theorem compact_limit [T2Space X] [CompactSpace X] (u : Ultrafilter ℕ)
    {g : ℕ → X → ℝ} (hi : ∀ n, Integrable (g n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] g n)
    {C : ℝ} (hb : ∀ n, (∫ x, g n x ∂μ) ≤ C) :
    ∃ ν : FiniteMeasure X, (ν.mass : ℝ) ≤ C ∧ Converges μ g u ν := by
  let f (n : ℕ) := ofDensity (hi n) (hp n)
  have hc : 0 ≤ C := (integral_nonneg_of_ae (hp 0)).trans (hb 0)
  let d : ℝ≥0 := ⟨C, hc⟩
  have hm : {ν : FiniteMeasure X | ν.mass ≤ d} ∈ u.map f := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro n
    change (f n).mass ≤ d
    change ((f n).mass : ℝ) ≤ C
    rw [ofDensity_mass]
    exact hb n
  obtain ⟨ν, hν, ht⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X d).ultrafilter_le_nhds' (u.map f) hm
  have ht' : Tendsto f u (𝓝 ν) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact ht
  refine ⟨ν, hν, fun φ => ?_⟩
  have hl := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht' φ
  simp only [f, ofDensity_integral] at hl
  exact hl

end IET.Mass
end
