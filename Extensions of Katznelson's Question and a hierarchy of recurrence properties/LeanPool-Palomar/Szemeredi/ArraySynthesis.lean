module
public import Szemeredi.ArrayCombine

/-!
# Sampling a coupled grid under reference and witness input

The coupling may be produced by the posterior construction. Only its
reference law is required. All joint tests of the output conditional on
the marks, and all face-local tests on the coupled input-output pair,
then have their required laws for witness input as well.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Lift

variable {L X Y Z J T Ω : Type} [PartialOrder J] [Fintype J] [MeasurableSpace L]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [mt : MeasurableSpace T]
  [MeasurableSpace Ω] {ρ ω : ProbabilityMeasure (Cell J L)} {τ : Measure T}
  {η : Measure Ω} [IsProbabilityMeasure τ]
  {P : Cell J L × T → Cell J X} {Q : Cell J L × T → Cell J Y}

theorem local_pair (h : Hierarchy ρ ω) (hp : LocalGrid id P) (hq : LocalGrid id Q)
    (j : J) {E : Set (Cell J X × Cell J Y)}
    (he : MeasurableSet[(field X (Iic j)).prod (field Y (Iic j))] E) :
    ((ω : Measure (Cell J L)).prod τ) ((fun z => (P z,Q z)) ⁻¹' E) =
      ((ρ : Measure (Cell J L)).prod τ) ((fun z => (P z,Q z)) ⁻¹' E) := by
  have ha : MeasurableSet[(field L (Iic j)).prod mt] ((fun z => (P z,Q z)) ⁻¹' E) :=
    ((hp.subfield j).prodMk (hq.subfield j)) he
  have hm : MeasurableSet ((fun z => (P z,Q z)) ⁻¹' E) :=
    sup_le ((MeasurableSpace.comap_mono (Hierarchy.field_le _ _)).trans measurable_fst.comap_le)
      measurable_snd.comap_le _ ha
  rw [Measure.prod_apply_symm hm,Measure.prod_apply_symm hm]
  refine lintegral_congr_ae (Eventually.of_forall fun v => h.agree_lower j _ ?_)
  have ht : Measurable[field L (Iic j),(field L (Iic j)).prod mt]
      (fun x : Cell J L => (x,v)) := measurable_id.prodMk measurable_const
  exact ht ha

variable {W : Cell J L × T → Cell J Z} {a : Ω → Cell J X} {b : Ω → Cell J Y}
  {m : Cell J X → Cell J L} {read : Cell J Y → Cell J Z}

def paired (P : Cell J L × T → Cell J X)
    (R : Cell J X × Draws J → Cell J Y) (z : Cell J L × T × Draws J) :=
  (repeatDraw P z,feed P R z)

structure Realizes (ρ ω : ProbabilityMeasure (Cell J L)) (τ : Measure T)
    (P : Cell J L × T → Cell J X) (W : Cell J L × T → Cell J Z)
    (read : Cell J Y → Cell J Z) (R : Cell J X × Draws J → Cell J Y)
    (π : Measure (Cell J X × Cell J Y)) : Prop where
  local_rule : LocalGrid id R
  reference : MeasurePreserving (paired P R) ((ρ : Measure (Cell J L)).prod (τ.prod (draws J))) π
  fresh_ref : marked (ρ : Measure (Cell J L)) (τ.prod (draws J)) (read ∘ feed P R) =
    marked (ρ : Measure (Cell J L)) τ W
  fresh_wit : marked (ω : Measure (Cell J L)) (τ.prod (draws J)) (read ∘ feed P R) =
    marked (ω : Measure (Cell J L)) τ W
  faces : ∀ j (E : Set (Cell J X × Cell J Y)),
    MeasurableSet[(field X (Iic j)).prod (field Y (Iic j))] E →
    ((ω : Measure (Cell J L)).prod (τ.prod (draws J))) (paired P R ⁻¹' E) = π E

variable [StandardBorelSpace L] [StandardBorelSpace Y] [Nonempty Y]
  [CountablyGenerated T] [IsProbabilityMeasure η]

theorem Conditional.realize (h : Conditional η a b) (hh : Hierarchy ρ ω)
    (hp : LocalGrid id P) (hw : LocalGrid id W)
    (hr : ∀ j, Measurable[field Y (Iic j)] (fun z => read z j))
    (hm : Measurable m)
    (hold : MeasurePreserving P ((ρ : Measure (Cell J L)).prod τ) (η.map a))
    (he : ∀ᵐ z ∂((ρ : Measure (Cell J L)).prod τ), m (P z) = z.1)
    (hfresh : η.map (fun x => (m (a x), read (b x))) = marked (ρ : Measure (Cell J L)) τ W) :
    ∃ R, Realizes ρ ω τ P W read R (η.map (fun w => (a w,b w))) := by
  obtain ⟨R,hR,hS⟩ := h.sample
  have hmread : Measurable read :=
    Measurable.of_eval fun i => (hr i).mono (Hierarchy.field_le _ _) le_rfl
  have hpair := feed_law hold hR.meas hS
  have hr' := ((feed_marked hm hmread h.ma h.mb hold he hR.meas hS).trans hfresh)
  refine ⟨R,hR,hpair,hr',?_,?_⟩
  · have hx := hh.transfer_lift ((hp.feed hR).read hr) (hw.repeatDraw (U := Draws J))
      (hr'.trans (marked_repeat hw.meas).symm)
    exact hx.trans (marked_repeat hw.meas)
  · intro j E hE
    have hmE : MeasurableSet E := sup_le
      ((MeasurableSpace.comap_mono (Hierarchy.field_le _ _)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono (Hierarchy.field_le _ _)).trans measurable_snd.comap_le) _ hE
    exact (local_pair hh hp.repeatDraw (hp.feed hR) j hE).trans
      (hpair.measure_preimage hmE.nullMeasurableSet)

end Szemeredi.Graph.Lift
