module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup

/-! # Probability-preserving actions and exact recurrence predicates -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace Sharp

open scoped Filter

/-- Tail formulation; this requires hits outside every finite exceptional set. -/
def Returns {I : Type*} (R : Set I) (c : I → ℝ) (a : ℝ) : Prop :=
  ∀ u : ℝ, u < a → ∀ F : Set I, F.Finite → ∃ r ∈ R, r ∉ F ∧ u < c r

theorem returns_iff {I : Type*} (R : Set I) {c : I → ℝ} (a : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1) :
    Returns R c a ↔ (cofinite ⊓ 𝓟 R : Filter I).NeBot ∧ a ≤ limsup c (cofinite ⊓ 𝓟 R) := by
  have freq (u : ℝ) : (∃ᶠ i in cofinite ⊓ 𝓟 R, u < c i) ↔
      ∀ F : Set I, F.Finite → ∃ r ∈ R, r ∉ F ∧ u < c r := by
    rw [frequently_inf_principal, frequently_iff]
    constructor
    · intro h F hF
      obtain ⟨i,hi,hr,hu⟩ := h (U := Fᶜ) (by simpa using hF)
      exact ⟨i,hr,hi,hu⟩
    · intro h U hU
      obtain ⟨i,hr,hi,hu⟩ := h Uᶜ (mem_cofinite.mp hU)
      exact ⟨i,by simpa using hi,hr,hu⟩
  constructor
  · intro h
    have f (u) (hu : u < a) := (freq u).2 (h u hu)
    refine ⟨⟨fun h0 => ?_⟩,?_⟩
    · have hm := f (a-1) (by linarith)
      rw [h0] at hm
      exact frequently_bot hm
    exact le_of_forall_lt_imp_le_of_dense fun u hu =>
      le_limsup_of_frequently_le ((f u hu).mono fun _ h' => h'.le)
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hc'))
  · rintro ⟨h,h'⟩ u hu
    exact (freq u).1 (frequently_lt_of_lt_limsup
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hc)).isCoboundedUnder_le
      (hu.trans_le h'))

theorem Returns.mono {I : Type*} {R S : Set I} {c : I → ℝ} {a b : ℝ}
    (h : Returns R c a) (hrs : R ⊆ S) (hab : b ≤ a) : Returns S c b := by
  intro u hu F hf
  obtain ⟨r,hr,hf',e⟩ := h u (hu.trans_le hab) F hf
  exact ⟨r,hrs hr,hf',e⟩

variable {G : Type} [AddGroup G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def corr (μ : Measure X) (A : Set X) (T : X → X) : ℝ := μ.real (A ∩ T ⁻¹' A)

theorem prob_le_one [IsProbabilityMeasure μ] (A : Set X) : μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- An action by measurable, probability-preserving maps; the inverse at g is the map at -g. -/
structure Action (G : Type) [AddGroup G] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  T : G → X → X
  zero : ∀ x, T 0 x = x
  add : ∀ g h x, T (g+h) x = T g (T h x)
  mp : ∀ g, MeasurePreserving (T g) μ μ

/-- Definition 1.1(iii). The same predicate is defined for all real exponents. -/
def Nice (R : Set ℕ) (s : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ.real A →
      Returns R (fun r => corr μ A ((T : X → X)^[r])) (μ.real A ^ s)

/-- Appendix B uses the cofinite filter on the discrete group, not an ordering. -/
def GroupNice (R : Set G) (s : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : Action G μ)
    (A : Set X), MeasurableSet A → 0 < μ.real A →
      Returns R (fun r => corr μ A (T.T r)) (μ.real A ^ s)

theorem Nice.mono {R S : Set ℕ} {s t : ℝ} (h : Nice R s) (hr : R ⊆ S) (ht : s ≤ t) :
    Nice S t := by
  intro X m st μ pm T mp A ha hp
  exact (h μ T mp A ha hp).mono hr (Real.rpow_le_rpow_of_exponent_ge hp (prob_le_one _) ht)

theorem GroupNice.mono {R S : Set G} {s t : ℝ} (h : GroupNice R s) (hr : R ⊆ S) (ht : s ≤ t) :
    GroupNice S t := by
  intro X m st μ pm T A ha hp
  exact (h μ T A ha hp).mono hr (Real.rpow_le_rpow_of_exponent_ge hp (prob_le_one _) ht)

end Sharp
