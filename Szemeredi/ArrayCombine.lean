module
public import Szemeredi.ArrayAssemble

/-! # Composition of local draws and residual draws -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Lift

open Seeds

variable {L X Y Z J T U Ω : Type} [PartialOrder J] [MeasurableSpace L] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] [mt : MeasurableSpace T] [mu : MeasurableSpace U]
  [MeasurableSpace Ω]

def feed (p : L × T → X) (r : X × U → Y) (z : L × T × U) : Y := r (p (z.1,z.2.1),z.2.2)

theorem measurable_feed {p : L × T → X} {r : X × U → Y}
    (hp : Measurable p) (hr : Measurable r) : Measurable (feed p r) :=
  hr.comp ((hp.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd))

def repeatDraw (p : L × T → X) (z : L × T × U) : X := p (z.1,z.2.1)

theorem measurable_repeat {p : L × T → X} (hp : Measurable p) :
    Measurable (repeatDraw (U := U) p) :=
  hp.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

variable {ρ : Measure L} {τ : Measure T} {ν : Measure U} {η : Measure Ω}
  [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]

theorem feed_mp [IsProbabilityMeasure ρ] {p : L × T → X} {ξ : Measure X} (hp : MeasurePreserving p (ρ.prod τ) ξ) :
    MeasurePreserving (fun z => (p (z.1,z.2.1),z.2.2)) (ρ.prod (τ.prod ν)) (ξ.prod ν) :=
  (hp.prod (MeasurePreserving.id _)).comp (measurePreserving_prodAssoc _ _ _).symm

theorem repeat_mp : MeasurePreserving (fun z => (z.1,z.2.1)) (ρ.prod (τ.prod ν)) (ρ.prod τ) :=
  measurePreserving_fst.comp (measurePreserving_prodAssoc _ _ _).symm

theorem marked_repeat {p : L × T → X} (hp : Measurable p) :
    marked ρ (τ.prod ν) (repeatDraw p) = marked ρ τ p := by
  have hm := (repeat_mp (ρ := ρ) (τ := τ) (ν := ν))
  unfold marked
  conv_rhs => rw [← hm.map_eq, Measure.map_map (measurable_fst.prodMk hp) hm.measurable]
  rfl

theorem feed_law [IsProbabilityMeasure ρ] {p : L × T → X} {r : X × U → Y} {a : Ω → X} {b : Ω → Y}
    (hp : MeasurePreserving p (ρ.prod τ) (η.map a)) (hr : Measurable r)
    (hl : marked (η.map a) ν r = η.map (fun x => (a x,b x))) :
    MeasurePreserving (fun z => (repeatDraw p z,feed p r z)) (ρ.prod (τ.prod ν))
      (η.map (fun x => (a x,b x))) := by
  have H := feed_mp (ν := ν) hp
  refine ⟨(measurable_repeat hp.measurable).prodMk (measurable_feed hp.measurable hr),?_⟩
  rw [← hl,marked,← H.map_eq,Measure.map_map (measurable_fst.prodMk hr) H.measurable]
  rfl

theorem feed_marked [IsProbabilityMeasure ρ] {p : L × T → X} {r : X × U → Y} {a : Ω → X} {b : Ω → Y}
    {m : X → L} {read : Y → Z} (hm : Measurable m) (hd : Measurable read)
    (ha : Measurable a) (hb : Measurable b)
    (hp : MeasurePreserving p (ρ.prod τ) (η.map a)) (he : ∀ᵐ z ∂ρ.prod τ, m (p z) = z.1)
    (hr : Measurable r) (hl : marked (η.map a) ν r = η.map (fun x => (a x,b x))) :
    marked ρ (τ.prod ν) (read ∘ feed p r) = η.map (fun x => (m (a x),read (b x))) := by
  have H := feed_law hp hr hl
  have HH := congrArg (fun ξ => Measure.map (Prod.map m read) ξ) H.map_eq
  rw [Measure.map_map (hm.prodMap hd) H.measurable,Measure.map_map (hm.prodMap hd)
    (ha.prodMk hb)] at HH
  refine (Measure.map_congr ?_).trans HH
  filter_upwards [(repeat_mp (ν := ν)).quasiMeasurePreserving.ae he] with z hz
  exact Prod.ext hz.symm rfl

variable {P : Cell J L × T → Cell J X} {R : Cell J X × U → Cell J Y}

theorem LocalGrid.subfield (h : LocalGrid id P) (j : J) :
    Measurable[(field L (Iic j)).prod mt,field X (Iic j)] P := by
  apply measurable_iff_comap_le.mpr
  simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  have hle : field L (Iic i) ≤ field L (Iic j) :=
    iSup_le fun k => iSup_le fun hk => le_localField (coordinate L)
      (show k ∈ Iic j from le_trans hk hi)
  exact (h i).comap_le.trans
    (sup_le_sup (MeasurableSpace.comap_mono hle) le_rfl)

theorem LocalGrid.feed (hp : LocalGrid id P) (hr : LocalGrid id R) : LocalGrid id (Lift.feed P R) := by
  intro j
  let _ := field L (Iic j)
  let _ := field X (Iic j)
  exact measurable_feed (hp.subfield j) (hr j)

theorem LocalGrid.repeatDraw (hp : LocalGrid id P) :
    LocalGrid id (Lift.repeatDraw (U := U) P) := by
  intro j
  let _ := field L (Iic j)
  exact measurable_repeat (hp j)

theorem LocalGrid.read {r : Cell J X → Cell J Y}
    (hr : ∀ j, Measurable[field X (Iic j)] (fun z => r z j)) (hp : LocalGrid id P) :
    LocalGrid id (r ∘ P) := by
  intro j
  exact (hr j).comp (hp.subfield j)

end Szemeredi.Graph.Lift
