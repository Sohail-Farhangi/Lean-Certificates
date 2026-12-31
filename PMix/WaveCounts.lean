module

public import PMix.WavePoly

/-! # Grouping a bounded weight by finitely many integer differences -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter


variable {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f D : X → ℝ} {s : Finset ℤ}

def counts (m : Measure X) (D f : X → ℝ) (d : ℤ) : ℝ :=
  ∫ x, {y | D y = d}.indicator f x ∂m

theorem group_weights (hf : Integrable f m) (hd : Measurable D)
    (hs : ∀ᵐ x ∂m, ∃ d ∈ s, D x = d) (g : ℤ → ℂ) (G : X → ℂ)
    (he : ∀ᵐ x ∂m, ∀ d ∈ s, D x = d → f x ≠ 0 → G x = g d) :
    (∑ d ∈ s, (counts m D f d : ℂ) * g d) = ∫ x, (f x : ℂ) * G x ∂m := by
  let u (d : ℤ) (x : X) := (({y | D y = d}.indicator f x : ℝ) : ℂ) * g d
  have hu (d : ℤ) : Integrable (u d) m :=
    ((hf.indicator (measurableSet_eq_fun hd measurable_const)).ofReal).mul_const _
  have hi (d : ℤ) : (counts m D f d : ℂ) * g d = ∫ x, u d x ∂m := by
    rw [counts,← integral_complex_ofReal,← integral_mul_const]
  simp_rw [hi]
  rw [← integral_finsetSum _ (fun d _ ↦ hu d)]
  apply integral_congr_ae
  filter_upwards [hs,he] with x hx h
  obtain ⟨d,hd,hdx⟩ := hx
  dsimp only [u]
  rw [Finset.sum_eq_single_of_mem d hd,Set.indicator_of_mem (show x ∈ {y | D y = d} from hdx)]
  · by_cases hz : f x = 0
    · simp [hz]
    rw [h d hd hdx hz]
  intro a _ ha
  have ho : x ∉ {y | D y = a} := fun heq ↦ ha (Int.cast_injective (α := ℝ)
    ((show D x = a from heq).symm.trans hdx))
  rw [Set.indicator_of_notMem ho,Complex.ofReal_zero,zero_mul]

theorem counts_ray (hf : Integrable f m) (hd : Measurable D)
    (hs : ∀ᵐ x ∂m, ∃ d ∈ s, D x = d) (t : ℝ) :
    ray s (counts m D f) t = ∫ x, phase (t * D x) * f x ∂m := by
  unfold ray
  rw [group_weights hf hd hs _ (fun x ↦ phase (t * D x))
    (.of_forall (fun x d _ hd _ ↦ by rw [hd]))]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

end PMix.Motion
