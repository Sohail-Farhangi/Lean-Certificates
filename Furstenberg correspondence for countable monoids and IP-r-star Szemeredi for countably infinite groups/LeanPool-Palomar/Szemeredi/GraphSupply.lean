module
public import Szemeredi.GraphClopens
public import Szemeredi.GraphFortify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Encoding a seed and reserving an independent uniform for corrections -/
open MeasurableSpace ProbabilityTheory
namespace Bits

abbrev Code := ℕ → Bool
abbrev unif := (volume : Measure unitInterval)
variable {T X Ω : Type} [m : MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Ω]

section Encoding
variable [CountablyGenerated T]

def encode (t : T) : Code := fun i =>
  Diagram.paint (natGeneratingSequence T i) t

theorem encode_meas : Measurable (encode (T := T)) :=
  measurable_pi_iff.mpr fun i => Diagram.paint_meas (measurableSet_natGeneratingSequence i)

theorem encode_field : (inferInstance : MeasurableSpace Code).comap (encode (T := T)) = m := by
  classical
  refine le_antisymm encode_meas.comap_le ?_
  conv_lhs => rw [← generateFrom_natGeneratingSequence T]
  refine generateFrom_le ?_
  rintro _ ⟨i,rfl⟩
  refine measurableSet_comap.mpr ⟨{x : Code | x i = true},
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const,?_⟩
  ext t
  change Diagram.paint (natGeneratingSequence T i) t = true ↔ t ∈ natGeneratingSequence T i
  exact decide_eq_true_iff

variable [StandardBorelSpace T] [Nonempty T]

theorem decode_exists : ∃ f : Code → T, Measurable f ∧ ∀ t, f (encode t) = t := by
  have h : Measurable[MeasurableSpace.comap encode (inferInstance : MeasurableSpace Code)]
      (id : T → T) := Measurable.of_comap_le (by rw [encode_field,MeasurableSpace.comap_id])
  obtain ⟨f,hf,he⟩ := h.exists_eq_measurable_comp
  exact ⟨f,hf,fun t => (congrFun he t).symm⟩

end Encoding

structure Supply (τ : Measure T) where
  split : unitInterval → (T × unitInterval) × unitInterval
  mp : MeasurePreserving split unif ((τ.prod unif).prod unif)

theorem supply_exists (τ : Measure T) [IsProbabilityMeasure τ] [StandardBorelSpace T] :
    Nonempty (Supply τ) := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure τ
  let π := (τ.prod unif).prod unif
  obtain ⟨g,hg,h⟩ := Seeds.sample_kernel (Kernel.const Unit π)
  exact ⟨⟨fun t => g ((),t),hg.comp measurable_prodMk_left,by simpa using h ()⟩⟩

namespace Supply
variable {τ : Measure T} [IsProbabilityMeasure τ] (K : Supply τ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]

def use (u : unitInterval) := (K.split u).1
def spare (u : unitInterval) := (K.split u).2

omit [IsProbabilityMeasure τ] in
theorem use_mp : MeasurePreserving K.use unif (τ.prod unif) :=
  measurePreserving_fst.comp K.mp

theorem split_mp : MeasurePreserving (fun z => ((z.1,K.use z.2),K.spare z.2))
    (μ.prod unif) ((μ.prod (τ.prod unif)).prod unif) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp ((MeasurePreserving.id μ).prod K.mp)

theorem spare_mp {f : Ω × (T × unitInterval) → X} (hf : Measurable f) :
    MeasurePreserving (fun z => (f (z.1,K.use z.2),K.spare z.2))
      (μ.prod unif) (((μ.prod (τ.prod unif)).map f).prod unif) :=
  ((show MeasurePreserving f (μ.prod (τ.prod unif)) _ from ⟨hf,rfl⟩).prod
    (MeasurePreserving.id unif)).comp K.split_mp

end Supply
end Bits
end Szemeredi.Graph
