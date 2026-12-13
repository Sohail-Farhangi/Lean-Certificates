module
public import Szemeredi.GraphHinge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Uniqueness of the law over two conditionally independent fields -/

open Seeds MeasurableSpace
variable {Ω : Type} {a b p : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ ν : Measure Ω}

def Agree (μ ν : Measure Ω) (a : MeasurableSpace Ω) : Prop :=
  ∀ A, MeasurableSet[a] A → μ A = ν A

namespace Agree

theorem mono (h : Agree μ ν a) (hb : b ≤ a) : Agree μ ν b := fun A hA => h _ (hb A hA)

theorem trim (h : Agree μ ν a) (ha : a ≤ m) : μ.trim ha = ν.trim ha := by
  apply @Measure.ext Ω a
  intro A hA
  rw [trim_measurableSet_eq ha hA,trim_measurableSet_eq ha hA,h _ hA]

theorem integrate (h : Agree μ ν a) (ha : a ≤ m)
    {f : Ω → ℝ} (hf : StronglyMeasurable[a] f) {B} (hb : MeasurableSet[a] B) :
    (∫ x in B, f x ∂μ) = ∫ x in B, f x ∂ν := by
  rw [setIntegral_trim ha hf hb,h.trim ha,← setIntegral_trim ha hf hb]

theorem integrable (h : Agree μ ν a) (ha : a ≤ m)
    {f : Ω → ℝ} (hf : StronglyMeasurable[a] f) (hi : Integrable f μ) :
    Integrable f ν := by
  apply integrable_of_integrable_trim ha
  rw [← h.trim ha]
  exact hi.trim ha hf

theorem bit_integral {A B : Set Ω} (ha : MeasurableSet A) :
    (∫ x in B, bit A x ∂μ) = μ.real (A ∩ B) := by
  rw [bit,integral_indicator_one ha,Measure.real,Measure.real,Measure.restrict_apply ha]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem projection (ha : a ≤ m) (hb : b ≤ m) (hp : p ≤ b)
    (h : Agree μ ν (a ⊔ p)) (hg : Agree μ ν b)
    {A : Set Ω} (hA : MeasurableSet[a] A) :
    μ[bit A | p] =ᵐ[ν] ν[bit A | p] := by
  have hm : StronglyMeasurable[p] μ[bit A | p] := stronglyMeasurable_condExp
  have hi := hg.integrable hb (hm.mono hp) integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (hp.trans hb) (integrable_bit (ha _ hA))
    (fun _ _ _ => hi.integrableOn) ?_ hm.aestronglyMeasurable
  intro B hB _
  have hs : MeasurableSet[a ⊔ p] (A ∩ B) :=
    ((show a ≤ a ⊔ p from le_sup_left) _ hA).inter ((show p ≤ a ⊔ p from le_sup_right) _ hB)
  rw [← hg.integrate hb (hm.mono hp) (hp _ hB), setIntegral_condExp
    (hp.trans hb) (integrable_bit (ha _ hA)) hB,bit_integral (ha _ hA),
    bit_integral (ha _ hA),Measure.real,Measure.real,h _ hs]

theorem gen (ha : a ≤ m) {C : Set (Set Ω)} (he : a = generateFrom C) (hc : IsPiSystem C)
    (h : ∀ A ∈ C, μ A = ν A) : Agree μ ν a := by
  have heq : μ.trim ha = ν.trim ha := by
    refine ext_of_generate_finite C he hc ?_ ?_
    · intro D hD
      have hd : MeasurableSet[a] D := he ▸ measurableSet_generateFrom hD
      rw [trim_measurableSet_eq ha hd,trim_measurableSet_eq ha hd,h _ hD]
    · rw [trim_measurableSet_eq ha MeasurableSet.univ,trim_measurableSet_eq ha MeasurableSet.univ]
      simp
  intro D hD
  rw [← trim_measurableSet_eq ha hD,heq,trim_measurableSet_eq ha hD]

theorem join (ha : a ≤ m) (hb : b ≤ m) (hp : p ≤ b)
    (h : Agree μ ν (a ⊔ p)) (hg : Agree μ ν b)
    (hu : RelativeTo μ a b p) (hv : RelativeTo ν a b p) : Agree μ ν (a ⊔ b) := by
  let C := {D : Set Ω | ∃ A B, MeasurableSet[a] A ∧ MeasurableSet[b] B ∧ D = A ∩ B}
  have hc : IsPiSystem C := by
    rintro _ ⟨A,B,hA,hB,rfl⟩ _ ⟨E,F,hE,hF,rfl⟩ _
    exact ⟨A ∩ E,B ∩ F,hA.inter hE,hB.inter hF,by ext; simp; tauto⟩
  have he : a ⊔ b = generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (generateFrom_le ?_)
    · intro E hE
      exact measurableSet_generateFrom ⟨E,univ,hE,.univ,(inter_univ E).symm⟩
    · intro E hE
      exact measurableSet_generateFrom ⟨univ,E,.univ,hE,(univ_inter E).symm⟩
    · rintro _ ⟨A,B,hA,hB,rfl⟩
      exact ((show a ≤ a ⊔ b from le_sup_left) _ hA).inter
        ((show b ≤ a ⊔ b from le_sup_right) _ hB)
  refine gen (sup_le ha hb) he hc ?_
  rintro _ ⟨A,B,hA,hB,rfl⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real _ = ν.real _
  have hi := integrable_bit (μ := μ) (ha _ hA)
  have hi' := integrable_bit (μ := ν) (ha _ hA)
  have ht := ((projection ha hb hp h hg hA).trans (hv _ hA).symm)
  have hm : StronglyMeasurable[b] μ[bit A | p] := stronglyMeasurable_condExp.mono hp
  rw [← bit_integral (ha _ hA),← bit_integral (ha _ hA),← setIntegral_condExp hb hi hB,
    ← setIntegral_condExp hb hi' hB]
  exact (integral_congr_ae (ae_restrict_of_ae (hu _ hA))).trans
    ((hg.integrate hb hm hB).trans (integral_congr_ae (ae_restrict_of_ae ht)))

end Agree
end Szemeredi.Graph
