module

public import IET.MassCompact
public import IET.MassCesaro
public import IET.MassSeparation

/-! # An absolutely continuous component of the backward limit

We take weak limits on a compact metrizable total space. Passing the
two-test estimate to any such limit prevents all of its mass from
becoming singular. The backward map needs only preserve the probability
measure for this part of the argument.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem preserving_integral {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  have h : AEStronglyMeasurable f (μ.map T) := by rw [hT.map_eq]; exact hf.aestronglyMeasurable
  exact (integral_map hT.aemeasurable h).symm.trans (by rw [hT.map_eq])

variable [TopologicalSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- Any weak limit of the averaged densities satisfies the same
coercive inequality as every summand. -/
theorem limit_test_bound {f g : ℕ → X → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hf : ∀ n, Integrable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hl : ∀ n, a ≤ ∫ x, f n x ∂μ) (hu : ∀ n, (∫ x, g n x ∂μ) ≤ d)
    (hs : ∀ n, ∀ᵐ x ∂μ, f n x ^ 2 ≤ g n x)
    {l : Filter ℕ} [l.NeBot] {ν : Measure X} (hc : Converges μ (avg g) l ν)
    (φ : X →ᵇ ℝ) :
    a ^ 2 ≤ (d + 1) * (∫ x, φ x ^ 2 ∂ν) + (d + 1) ^ 2 * ∫ x, (1 - φ x) ^ 2 ∂μ := by
  have ht := hc (squared φ)
  simp only [squared_apply] at ht
  exact ge_of_tendsto ((ht.const_mul (d + 1)).add_const _) <|
    .of_forall (avg_test_bound ha hd hf hg hl hu hs φ)

variable [TopologicalSpace.MetrizableSpace X]

/-- The averaged backward trace has a nonzero absolutely continuous
part in every weak limit. -/
theorem limit_density_positive {f g : ℕ → X → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hf : ∀ n, Integrable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hl : ∀ n, a ≤ ∫ x, f n x ∂μ) (hu : ∀ n, (∫ x, g n x ∂μ) ≤ d)
    (hs : ∀ n, ∀ᵐ x ∂μ, f n x ^ 2 ≤ g n x)
    {l : Filter ℕ} [l.NeBot] {ν : Measure X} [IsFiniteMeasure ν]
    (hc : Converges μ (avg g) l ν) :
    0 < ∫ x, (ν.rnDeriv μ x).toReal ∂μ :=
  density_positive (nonsingular_of_tests ha (show 0 < d + 1 by positivity)
    (limit_test_bound ha hd hf hg hl hu hs hc))

/-- Take T to be the inverse skew-product map, and f n the normalized
Frobenius norm of the prefix product of length n. -/
theorem backward_limit [CompactSpace X] (u : Ultrafilter ℕ) {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : ℕ → X → ℝ} {a d : ℝ}
    (ha : 0 < a) (hf : ∀ n, Integrable (f n) μ)
    (hs : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (hl : ∀ n, a ≤ ∫ x, f n x ∂μ) (hu : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ d) :
    ∃ ν : FiniteMeasure X, (ν.mass : ℝ) ≤ d ∧
      Converges μ (avg (fun n x => f n (T^[n] x) ^ 2)) u ν ∧
      0 < ∫ x, ((ν : Measure X).rnDeriv μ x).toReal ∂μ := by
  let F (n : ℕ) (x : X) := f n (T^[n] x)
  let G (n : ℕ) (x : X) := F n x ^ 2
  have hF (n : ℕ) : Integrable (F n) μ := (hT.iterate n).integrable_comp_of_integrable (hf n)
  have hG (n : ℕ) : Integrable (G n) μ := (hT.iterate n).integrable_comp_of_integrable (hs n)
  have hp (n : ℕ) : 0 ≤ᵐ[μ] G n := .of_forall fun _ => sq_nonneg _
  have hL (n : ℕ) : a ≤ ∫ x, F n x ∂μ :=
    (hl n).trans_eq (preserving_integral (hT.iterate n) (hf n)).symm
  have hU (n : ℕ) : (∫ x, G n x ∂μ) ≤ d :=
    (preserving_integral (hT.iterate n) (hs n)).trans_le (hu n)
  have hd : 0 ≤ d := (integral_nonneg_of_ae (hp 0)).trans (hU 0)
  obtain ⟨ν, hν, hc⟩ := compact_limit u (avg_integrable hG) (avg_nonneg hp)
    (avg_integral_le hG hU)
  exact ⟨ν, hν, hc, limit_density_positive ha hd hF hG hL hU
    (fun _ => .of_forall fun _ => le_rfl) hc⟩

end IET.Mass
end
