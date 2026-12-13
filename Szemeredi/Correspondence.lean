module

public import Szemeredi.Hull
public import Szemeredi.Maximize

/-! # The monoid correspondence principle with a single ergodic witness -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
namespace Szemeredi
universe v
variable {S : Type*} [Monoid S] [Countable S]

def Compatible {X : Type*} (T : S → X → X) (A : Set X) (B : Set S) : Prop :=
  ∀ (x : X) (F : Finset S), (∀ s ∈ F, T s x ∈ A) → ∃ t, ∀ s ∈ F, s * t ∈ B

theorem bool_meas {X : Type*} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    Measurable A.boolIndicator := by
  intro V _
  rcases A.preimage_boolIndicator V with h | h | h | h <;>
    rw [h] <;> first | exact hA | exact hA.compl | exact MeasurableSet.empty | exact MeasurableSet.univ

/-- Transfer a probability system into the hereditary hull by its binary names. -/
theorem name_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : S → X → X)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s * t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X}
    (hA : MeasurableSet A) {B : Set S} (hc : Compatible T A B) :
    μ.real A ≤ dmp B := by
  let f : X → hull B := fun x => ⟨fun s => A.boolIndicator (T s x),
    fun F hF => hc x F (fun s hs => (A.mem_iff_boolIndicator _).mpr (hF s hs))⟩
  have hf : Measurable f :=
    (Measurable.of_eval fun s => (bool_meas hA).comp (mp s).measurable).subtype_mk
  let ν : ProbabilityMeasure (hull B) := μ.toProbabilityMeasure.map f
  have hfν : MeasurePreserving f μ (ν : Measure (hull B)) := ⟨hf,rfl⟩
  have hi : Invariant ν := by
    intro s
    apply hfν.of_semiconj (mp s) _ (continuous_shift B s).measurable
    intro x
    apply Subtype.ext
    funext a
    exact congrArg A.boolIndicator (hm a s x).symm
  have he : f ⁻¹' hit B = A := by
    ext x
    change A.boolIndicator (T 1 x) = true ↔ x ∈ A
    rw [h1]
    exact (A.mem_iff_boolIndicator x).symm
  have h := hfν.measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet
  rw [he] at h
  exact h.le.trans (le_dmp ν hi)

theorem pattern_bound {B : Set S} (μ : ProbabilityMeasure (hull B)) (hμ : Invariant μ)
    {P : Type v} (φ : P → S) (F : Finset P) :
    (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
      dmp {t | ∀ p ∈ F, φ p * t ∈ B} := by
  classical
  refine name_bound (μ : Measure (hull B)) (shift B) (shift_one B) (shift_mul B) hμ
    (MeasurableSet.biInter F.countable_toSet (fun p _ =>
      (hit_clopen B).isClosed.measurableSet.preimage (hμ (φ p)).measurable)) ?_
  intro x L hL
  let u : P × S → S := fun z => φ z.1 * z.2
  obtain ⟨t,ht⟩ := x.property ((F ×ˢ L).image u) (by
    intro a ha
    obtain ⟨⟨p,l⟩,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hp,hl⟩ := Finset.mem_product.mp hp
    have he := mem_iInter₂.mp (hL l hl) p hp
    change x.val (1 * φ p * l) = true at he
    rw [one_mul] at he
    exact he)
  refine ⟨t,fun l hl p hp => ?_⟩
  rw [← mul_assoc]
  exact ht _ (Finset.mem_image.mpr ⟨(p,l),Finset.mem_product.mpr ⟨hp,hl⟩,rfl⟩)

def JointlyErgodic {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ A : Set (hull B), MeasurableSet A →
    (∀ s, (shift B s) ⁻¹' A =ᵐ[(μ : Measure (hull B))] A) →
    (μ : Measure (hull B)) A = 0 ∨ (μ : Measure (hull B)) Aᶜ = 0

theorem attaining (B : Set S) :
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧ JointlyErgodic μ := by
  obtain ⟨μ,hi,hmax,he⟩ := exists_ergodic_maximizer (shift B) (continuous_shift B)
    (hit B) (hit_clopen B) (invariant_nonempty B)
  refine ⟨μ,hi,le_antisymm (le_dmp μ hi) (csSup_le (values_nonempty B) ?_),he⟩
  rintro _ ⟨ν,hν,rfl⟩
  exact hmax ν hν

/-- Theorem 2.4. The system is specified explicitly, before the pattern quantifiers. -/
theorem furstenbergCorrespondence (B : Set S) :
    CompactSpace (hull B) ∧ MetrizableSpace (hull B) ∧ BorelSpace (hull B) ∧
    (∀ s, Continuous (shift B s)) ∧ (∀ x, shift B 1 x = x) ∧
    (∀ a b x, shift B (a * b) x = shift B a (shift B b x)) ∧ IsClopen (hit B) ∧
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∀ (P : Type v) [Monoid P] (φ : P →* S) (F : Finset P),
        (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
          dmp {t | ∀ p ∈ F, φ p * t ∈ B} := by
  obtain ⟨μ,hi,hm,he⟩ := attaining B
  exact ⟨inferInstance, inferInstance, inferInstance, continuous_shift B, shift_one B,
    shift_mul B, hit_clopen B, μ, hi, he, hm, fun _ _ φ F => pattern_bound μ hi φ F⟩

end Szemeredi
