module
public import Szemeredi.ArrayCopies
public import Szemeredi.ArrayCode

/-! # Residual sampling from raw replicated observations -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph

variable {Ω J X Y : Type} [MeasurableSpace Ω] [PartialOrder J]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω}

theorem Split.conditional {a : Ω → Cell J X} {b : Ω → Cell J Y}
    (h : Split μ (Lift.obs b) (Lift.obs a)) (ha : Measurable a) (hb : Measurable b) :
    Lift.Conditional μ a b :=
  ⟨ha,hb,h.sub,Split.below_self _ h.mono,h.separate,h.labels⟩

end Szemeredi.Graph

namespace Szemeredi.Seeds.Array

open Graph (Face)

variable {Ω : Type} {d : ℕ} {B : Set ℕ} {x : Cell d} {F : Bits d Ω}

abbrev faceField (F : Bits d Ω) (B : Set ℕ) (x : Cell d) (i : Face d) :=
  scope F B x i.val

theorem face_lower (F : Bits d Ω) (B : Set ℕ) (x : Cell d) (i : Face d) :
    Graph.lower (faceField F B x) i = strict F B x i.val := by
  rw [strict_eq_lower]
  apply le_antisymm
  · exact iSup_le fun j => iSup_le fun hj =>
      le_localField _ (show j.val ∈ Iio i.val from hj)
  refine iSup_le fun j => iSup_le fun hj => ?_
  have ht : j < i.val := hj
  have hn : j ≠ Finset.univ := ne_of_lt (ht.trans_le (Finset.subset_univ _))
  exact le_localField (faceField F B x) (show (⟨j,hn⟩ : Face d) ∈ Iio i from ht)

def record (F : Bits d Ω) (B : Set ℕ) (x : Cell d) (w : Ω) (i : Face d) : Code d :=
  mask F (block B x i.val) w

theorem record_field (F : Bits d Ω) (B : Set ℕ) (x : Cell d) :
    Graph.Lift.obs (record F B x) = faceField F B x :=
  funext fun i => observed_mask F (block B x i.val)

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Cell d → Face d → MeasurableSpace Ω}

theorem record_meas (hF : ∀ a, MeasurableSet (F a)) : Measurable (record F B x) := by
  apply Measurable.of_eval
  intro i
  apply measurable_iff_comap_le.mpr
  exact (observed_mask F (block B x i.val)).le.trans (field_le hF _)

theorem split_copies (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hF : ∀ a, MeasurableSet (F a)) (he : Exchangeable μ F)
    (hc : ∀ j : Face d, Nonempty (Copies μ F j.val (fun y => M y j)
      (fun y => Graph.lower (M y) j)))
    (hs : ∀ j, M x j ≤ faceField F B x j) (hm : Monotone (M x)) :
    Graph.Split μ (faceField F B x) (M x) := by
  refine ⟨fun _ => field_le hF _,hs,fun _ _ h => scope_mono h,hm,?_,?_⟩
  · intro i
    rw [face_lower]
    apply (subgrid_scope hB hx hF he i.val).shrink (field_le hF _) (field_le hF _)
    · refine iSup_le fun j => iSup_le fun hj => scope_outside hx ?_
      obtain ⟨k,hk,hn⟩ := Finset.not_subset.mp (show ¬ i.val ⊆ j.val from hj)
      exact ⟨k,hk,Or.inl hn⟩
    rw [← face_lower]
    exact Graph.Split.past _ _
  intro i
  rw [face_lower]
  obtain ⟨C⟩ := hc i
  apply C.local hB' hx hF
  rw [← face_lower]
  exact iSup_mono fun _ => iSup_mono fun _ => hs _

theorem local_copies {X : Type} [MeasurableSpace X] {a : Ω → Graph.Cell (Face d) X}
    (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hF : ∀ z, MeasurableSet (F z)) (he : Exchangeable μ F)
    (hc : ∀ j : Face d, Nonempty (Copies μ F j.val (fun y => M y j)
      (fun y => Graph.lower (M y) j)))
    (hs : ∀ j, M x j ≤ faceField F B x j) (hm : Monotone (M x))
    (ha : Measurable a) (ha' : Graph.Lift.obs a = M x) :
    Graph.Lift.Conditional μ a (record F B x) := by
  refine Graph.Split.conditional ?_ ha (record_meas hF)
  rw [ha',record_field]
  exact split_copies hB hB' hx hF he hc hs hm

end Szemeredi.Seeds.Array
