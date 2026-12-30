module

public import Sharp.Gram

/-! # Sharp atom bound for characters on any dual parameter space -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {G : Type} [AddGroup G] {X : Type*} [MeasurableSpace X]

/-- A measurable family of unitary characters, in Fourier-transform sign convention. -/
structure Phases (Z : G → X → ℂ) : Prop where
  meas : ∀ g, Measurable (Z g)
  unit : ∀ g x, ‖Z g x‖ = 1
  zero : ∀ x, Z 0 x = 1
  diff : ∀ g h x, Z (g-h) x = Z g x * conj (Z h x)

variable {Z : G → X → ℂ} {μ : Measure X} [IsProbabilityMeasure μ]
  {A : Set X} {E : Set G} {s : ℝ}

def transReal (Z : G → X → ℂ) (μ : Measure X) (g : G) := (∫ x, Z g x ∂μ).re

theorem Phases.L2 (h : Phases Z) (g : G) : MemLp (Z g) 2 μ :=
  (memLp_const (1:ℂ)).mono (h.meas g).aestronglyMeasurable
    (ae_of_all _ (fun x => by simp [h.unit]))

theorem Phases.dom (h : Phases Z) (hA : MeasurableSet A) (he : ∀ x ∈ A, ∀ g, Z g x = 1) :
    Dominates (transReal Z μ) (μ.real A) := by
  constructor
  · simp [transReal,h.zero]
  · intro g
    have hneg (x) : Z (-g) x = conj (Z g x) := by
      simpa [h.zero] using h.diff 0 g x
    simp [transReal, hneg, integral_conj]
  intro I fi v a
  let Y := fun i => Z (v i)
  have hy (i) : MemLp (Y i) 2 μ := h.L2 _
  have hid (i j) : transReal Z μ (v i - v j) = (∫ x, Y i x * conj (Y j x) ∂μ).re := by
    simp only [transReal,h.diff,Y]
  simp_rw [hid]
  rw [← integrated_gram a Y hy]
  have hm : MemLp (linComb a Y) (↑(2:ℕ)) μ := by simpa using linComb_mem a Y hy
  have e : μ.real A * (∑ i, a i)^2 =
      ∫ x, A.indicator (fun _ => (∑ i, a i)^2) x ∂μ := by
    rw [integral_indicator_const _ hA, smul_eq_mul]
  rw [e]
  apply integral_mono ((integrable_const _).indicator hA) hm.integrable_norm_pow'
  intro x
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, linComb, Y, he x hx, mul_one, ← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,le_refl]
  · rw [Set.indicator_of_notMem hx]
    exact sq_nonneg _

theorem Phases.optimal [Countable G] (h : Phases Z) (hA : MeasurableSet A)
    (he : ∀ x ∈ A, ∀ g, Z g x = 1) (hz : ∀ r ∈ E, (∫ x, Z r x ∂μ) = 0)
    (hs : 2 < s) (hn : GroupNice E s) : μ.real A ≤ beta s :=
  (h.dom hA he).optimal (fun g hg => by rw [transReal,hz _ hg,Complex.zero_re]) hs hn

end Sharp
