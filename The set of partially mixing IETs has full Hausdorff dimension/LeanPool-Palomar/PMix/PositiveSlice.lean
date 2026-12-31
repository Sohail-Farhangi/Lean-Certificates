module

public import PMix.Consequences
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! # A positive-area slice for a dominated subprobability

A Hahn decomposition replaces the conditional-probability threshold in §14.
This formulation only uses measure inequalities on the source space; in
particular it does not require any choice of regular conditional probabilities.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}
  [IsProbabilityMeasure m] [IsFiniteMeasure ν] {E : Set X}

theorem positive_slice (hν : ν ≤ m) (hE : MeasurableSet E)
    (h : m.real E < ν.real univ) :
    ∃ (Q : Set X) (τ : ℝ), MeasurableSet Q ∧ Q ⊆ Eᶜ ∧ 0 < m.real Q ∧ 0 < τ ∧
      ∀ B ⊆ Q, MeasurableSet B → τ * m.real B ≤ ν.real B := by
  let τ := (ν.real univ - m.real E)/2
  have ht : 0 < τ := half_pos (sub_pos.mpr h)
  let ν' := ENNReal.ofReal τ • m
  have : IsFiniteMeasure ν' := by
    constructor
    rw [show ν' = ENNReal.ofReal τ • m from rfl, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    exact ENNReal.ofReal_lt_top
  obtain ⟨S,hS,hl,hu⟩ := hahn_decomposition ν ν'
  have hb : ν.real Sᶜ ≤ τ := by
    have h' := (hu _ hS.compl subset_rfl).trans (measure_mono (subset_univ _))
    change ν Sᶜ ≤ (ENNReal.ofReal τ • m) univ at h'
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h'
    simpa only [measureReal_def, ENNReal.toReal_ofReal ht.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  refine ⟨S \ E, τ, hS.diff hE, fun _ hx ↦ hx.2, ?_, ht, ?_⟩
  · have h₁ : ν.real univ ≤ ν.real S + ν.real Sᶜ := by
      simpa only [union_compl_self] using (measureReal_union_le (μ := ν) S Sᶜ)
    have h₂ : ν.real S - m.real E ≤ m.real (S \ E) :=
      (sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top m E) (hν E)) _).trans
        ((le_measureReal_sdiff (measure_ne_top ν E)).trans
          (ENNReal.toReal_mono (measure_ne_top m _) (hν _)))
    dsimp [τ] at ht hb
    linarith only [ht,hb,h₁,h₂]
  · intro B hs hm
    have h' := ENNReal.toReal_mono (measure_ne_top ν B) (hl _ hm (hs.trans sdiff_subset))
    simpa only [measureReal_def,ν',Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le] using h'


/-- On each fixed off-alignment positive subset, some definite displacement
occurs on a definite area, throughout a whole sufficiently late tail. -/
def PersistentEscape (m : Measure X) (E : Set X) (d : ℕ → X → ℝ) : Prop :=
  ∀ Q : Set X, MeasurableSet Q → Q ⊆ Eᶜ → 0 < m.real Q →
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in atTop, δ ≤ m.real (Q ∩ {x | ε ≤ d a x})

theorem PersistentEscape.mass_bound {d : ℕ → X → ℝ}
    (h : PersistentEscape m E d) (hd : ∀ a, Measurable (d a))
    (hν : ν ≤ m) (hE : MeasurableSet E)
    (hsmall : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ N : ℕ,
      ∃ a ≥ N, ν.real {x | ε ≤ d a x} < δ) :
    ν.real univ ≤ m.real E := by
  by_contra! hc
  obtain ⟨Q,τ,hQ,hqe,hq,ht,hb⟩ := positive_slice hν hE hc
  obtain ⟨ε,δ,he,hδ,ha⟩ := h Q hQ hqe hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  obtain ⟨a,han,hl⟩ := hsmall ε (τ*δ) he (mul_pos ht hδ) N
  have h₁ := hb (Q ∩ {x | ε ≤ d a x}) inter_subset_left
    (hQ.inter (measurableSet_le measurable_const (hd a)))
  exact hl.not_ge (((mul_le_mul_of_nonneg_left (hN a han) ht.le).trans h₁).trans
    (measureReal_mono inter_subset_right))

end PMix
