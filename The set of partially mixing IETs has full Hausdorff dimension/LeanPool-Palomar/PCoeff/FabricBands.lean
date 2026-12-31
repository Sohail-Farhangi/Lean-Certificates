module

public import PCoeff.FabricVariation
public import PCoeff.FabricTimed
public import PMix.SlideTile
public import PMix.SlideShift
public import PMix.SlideUniform
public import PMix.SlideLayer

/-! # Vertical invariant measures on layers in a fixed sheet -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

def tile (i : Fin k) := {p : C.Points | C.label p = i}

theorem mtile (i : Fin k) : MeasurableSet (C.tile i) :=
  C.mlabel (measurableSet_singleton i)

theorem ht_in (p : C.Points) : C.ht p ∈ Ico 0 (C.r (C.label p)) := p.property

theorem rise (p : C.Points) (t : ℝ) (h : C.ht p + t ∈ Ico 0 (C.r (C.label p))) :
    C.label (C.V.move t p) = C.label p ∧ C.ht (C.V.move t p) = C.ht p + t := by
  have he : C.V.move t p = (⟨(p.val.1,C.ht p+t),h⟩ : C.Points) := by
    rw [V,RoofMap.realize_time]
    exact C.upMap.project_val (⟨(p.val.1,C.ht p+t),h⟩ : C.Points)
  rw [he]
  exact ⟨rfl,rfl⟩


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

theorem shift_height (i : Fin k) {S : Set ℝ} (hs : S ⊆ Ico 0 (C.r i))
    (t : ℝ) :
    {p | p ∈ C.tile i ∧ C.ht p + t ∈ S} =
      C.V.move t ⁻¹' {p | p ∈ (C.tile i ∩ C.ht ⁻¹' S) ∧ C.ht p - t ∈ Ico 0 (C.r i)} := by
  ext p
  change (C.label p = i ∧ C.ht p+t ∈ S) ↔
    (C.label (C.V.move t p) = i ∧ C.ht (C.V.move t p) ∈ S) ∧
      C.ht (C.V.move t p)-t ∈ Ico 0 (C.r i)
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨he,hy⟩ := C.rise p t (by rw [hp]; exact hs h)
    rw [he,hy,add_sub_cancel_right]
    exact ⟨⟨hp,h⟩,by rw [← hp]; exact C.ht_in p⟩
  rintro ⟨⟨hp,h⟩,ht⟩
  have he := C.rise (C.V.move t p) (-t) (by rw [hp,← sub_eq_add_neg]; exact ht)
  rw [← C.V.add,add_neg_cancel,C.V.zero] at he
  rw [he.1,he.2,add_assoc,neg_add_cancel,add_zero]
  exact ⟨hp,h⟩


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

def Invariant (m : Measure C.Points) := ∀ t, MeasurePreserving (C.V.move t) m m

theorem uniform_height [IsFiniteMeasure ν] (h : C.Invariant ν)
    (i : Fin k) {S : Set ℝ} (hs : S ⊆ Ico 0 (C.r i)) (hm : MeasurableSet S) :
    (volume.real S) * ν.real (C.tile i) =
      C.r i * ν.real (C.tile i ∩ C.ht ⁻¹' S) := by
  have hb := (C.mtile i).inter (hm.preimage C.mht)
  have he : volume S * ν (C.tile i) =
      volume (Ico (0:ℝ) (C.r i)) * ν (C.tile i ∩ C.ht ⁻¹' S) := by
    apply Slicing.compare (C.mtile i) hb C.mht hm measurableSet_Ico
    intro t
    rw [C.shift_height i hs t]
    exact (h t).measure_preimage
      (hb.inter (measurableSet_Ico.preimage (C.mht.sub measurable_const))).nullMeasurableSet
  have ht : 0 < C.r i := C.room.pos.trans_le (C.large i)
  simpa only [measureReal_def,ENNReal.toReal_mul,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ht.le] using congrArg ENNReal.toReal he


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

def Layer (E : Set C.Points) : Prop :=
  ∀ p q, C.label p = C.label q → C.ht p = C.ht q → (p ∈ E ↔ q ∈ E)

def leftMark (i : Fin k) (y : ℝ) := C.put (C.L i) y

theorem leftMark_meas (i : Fin k) : Measurable (C.leftMark i) :=
  by
    rw [show C.leftMark i = (fun z : ℝ × ℝ ↦ C.put z.1 z.2) ∘
      (fun t : ℝ ↦ (C.L i,t)) from rfl]
    exact C.mput.comp (measurable_const.prodMk measurable_id)

theorem leftMark_at {i : Fin k} {y : ℝ} (hy : y ∈ Ico 0 (C.r i)) :
    C.label (C.leftMark i y) = i ∧ C.ht (C.leftMark i y) = y := by
  have he := C.coords (i := i) (x := 0) ⟨le_rfl,C.pos i⟩ hy
  rw [add_zero] at he
  rw [leftMark,he]
  exact ⟨rfl,rfl⟩

def band (E : Set C.Points) (i : Fin k) :=
  Ico 0 (C.r i) ∩ C.leftMark i ⁻¹' E

theorem band_meas {E : Set C.Points} (h : MeasurableSet E) (i : Fin k) :
    MeasurableSet (C.band E i) :=
  measurableSet_Ico.inter (h.preimage (C.leftMark_meas _))

theorem band_eq {E : Set C.Points} (h : C.Layer E) (i : Fin k) :
    C.tile i ∩ C.ht ⁻¹' C.band E i = C.tile i ∩ E := by
  ext p
  by_cases hi : p ∈ C.tile i
  · have he : C.label p = i := hi
    have hy := C.ht_in p
    rw [he] at hy
    obtain ⟨hl,ht⟩ := C.leftMark_at hy
    have hm := h (C.leftMark i (C.ht p)) p (hl.trans he.symm) ht
    simp only [band,mem_inter_iff,mem_preimage,hi,hy,hm,true_and]
  simp only [mem_inter_iff,hi,false_and]


end PMix.Fixed.Fabric.Sheet
end
