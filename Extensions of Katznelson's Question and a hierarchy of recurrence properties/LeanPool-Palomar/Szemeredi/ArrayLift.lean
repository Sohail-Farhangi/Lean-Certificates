module
public import Szemeredi.ArrayJoint

/-!
# Local lifting under a singular change of input

Each output component may itself record countably many grid variables.
The integrating random seed is shared by all components. Equality of the
joint output law with the retained data transfers to the witness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph

open Seeds Moments.Sections Lift

variable {J Y : Type} {T X I : Type*} [PartialOrder J] [Fintype J]
  [MeasurableSpace Y] [mt : MeasurableSpace T] [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell J Y)} {τ : Measure T} [IsProbabilityMeasure τ]
  {s : I → J} {W V : Cell J Y × T → Cell I X}

def Lift.LocalGrid (s : I → J) (W : Cell J Y × T → Cell I X) : Prop :=
  ∀ i, Measurable[(field Y (Iic (s i))).prod mt] (fun z => W z i)

omit [Fintype J] in
theorem Lift.LocalGrid.tests_local (hw : LocalGrid s W)
    {A : I → Set X} (ha : ∀ i, MeasurableSet (A i)) :
    Local (fun i => Iic (s i)) (tests W A) :=
  ⟨fun i => measurable_const.indicator (hw i (ha i)), fun i z => by
    rw [Real.norm_eq_abs]
    exact abs_bit_le _ _⟩

omit [Fintype J] in
theorem Lift.LocalGrid.meas (hw : LocalGrid s W) : Measurable W := by
  apply Measurable.of_eval
  intro i
  refine (hw i).comp (show Measurable[_, (field Y (Iic (s i))).prod mt]
    (@id (Cell J Y × T)) from ?_)
  exact (measurable_fst.mono le_rfl (Hierarchy.field_le _ _)).prodMk measurable_snd

variable [Fintype I] [StandardBorelSpace Y] [CountablyGenerated T]

/-- The fresh-grid equality transfers jointly over the entire input mark. -/
theorem Hierarchy.transfer_lift (h : Hierarchy ρ ω) (hw : LocalGrid s W) (hv : LocalGrid s V)
    (href : marked (ρ : Measure (Cell J Y)) τ W = marked (ρ : Measure (Cell J Y)) τ V) :
    marked (ω : Measure (Cell J Y)) τ W = marked (ω : Measure (Cell J Y)) τ V := by
  refine marked_eq boxes_gen hw.meas hv.meas ?_
  rintro D ⟨A,ha,rfl⟩
  have he := mass_eq hw.meas hv.meas href (boxes_gen.meas
    (show box A ∈ boxes I X from ⟨A,ha,rfl⟩))
  rw [mass_box,mass_box] at he ⊢
  exact hierarchical_transfer h.strongRealization (fun i => IsLowerSet.Iic (s i))
    (fun i => h.agree_lower (s i)) (hw.tests_local ha) (hv.tests_local ha) he

omit [PartialOrder J] [Fintype J] [StandardBorelSpace Y] [CountablyGenerated T] in
/-- Retaining an extra mark does not change the conclusion, provided
the integrating randomness is independent of all the retained data. -/
theorem Lift.retain {Z : Type*} [MeasurableSpace Z] {π : Measure Z} [IsProbabilityMeasure π]
    {a : Z → Cell J Y} (ha : MeasurePreserving a π (ω : Measure (Cell J Y)))
    (hw : Measurable W) (hv : Measurable V)
    (he : marked (ω : Measure (Cell J Y)) τ W = marked (ω : Measure (Cell J Y)) τ V) :
    marked π τ (fun z => W (a z.1,z.2)) = marked π τ (fun z => V (a z.1,z.2)) := by
  refine marked_eq boxes_gen (hw.comp (ha.measurable.prodMap measurable_id))
    (hv.comp (ha.measurable.prodMap measurable_id)) fun D hd => ?_
  exact ha.quasiMeasurePreserving.ae_eq_comp (mass_eq hw hv he (boxes_gen.meas hd))

theorem Hierarchy.transfer_lift_marked {Z : Type*} [MeasurableSpace Z]
    {π : Measure Z} [IsProbabilityMeasure π]
    {a : Z → Cell J Y} (ha : MeasurePreserving a π (ω : Measure (Cell J Y)))
    (h : Hierarchy ρ ω) (hw : LocalGrid s W) (hv : LocalGrid s V)
    (href : marked (ρ : Measure (Cell J Y)) τ W = marked (ρ : Measure (Cell J Y)) τ V) :
    marked π τ (fun z => W (a z.1,z.2)) = marked π τ (fun z => V (a z.1,z.2)) :=
  retain ha hw.meas hv.meas (h.transfer_lift hw hv href)

end Szemeredi.Graph
