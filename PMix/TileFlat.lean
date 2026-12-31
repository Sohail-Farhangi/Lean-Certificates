module

public import PMix.PhaseVoice
public import PMix.SlideFraction

/-! # Conditional uniformity of a vertically constant event within a tower -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def Flat (E : Set C.Points) :=
  ∀ t : ℝ, ∀ᵐ p ∂C.area, C.ht p + t ∈ Ico 0 (B.r (C.label p)) →
    (p ∈ E ↔ C.V.move t p ∈ E)

theorem flat_event {f : C.Points → ℂ} (hz : Tuned z)
    (hf : Hull.Fixed C.area (action C.V) (C.voice z) f) (U : Set ℂ) :
    C.Flat (f ⁻¹' U) := by
  intro t
  filter_upwards [hf t] with p hp ht
  change C.voice z t p * f (C.V.move t p) = f p at hp
  rw [voice,C.tally_flat p ht,hz.zero,one_mul] at hp
  rw [mem_preimage,mem_preimage,hp]

variable [Countable K] [IsProbabilityMeasure C.area] {E : Set C.Points}
theorem flat_height (h : C.Flat E) (he : MeasurableSet E)
    (i : Fin (n+1)) {S : Set ℝ} (hs : S ⊆ Ico 0 (B.r i)) (hm : MeasurableSet S) :
    (volume.real S) * C.area.real (C.tile i ∩ E) =
      B.r i * C.area.real ((C.tile i ∩ C.ht ⁻¹' S) ∩ E) := by
  have hb := (C.mtile i).inter (hm.preimage C.mht)
  have hh : volume S * C.area (C.tile i ∩ E) =
      volume (Ico (0:ℝ) (B.r i)) * C.area ((C.tile i ∩ C.ht ⁻¹' S) ∩ E) := by
    apply Slicing.compare ((C.mtile i).inter he) (hb.inter he) C.mht hm measurableSet_Ico
    intro t
    refine Eq.trans ?_ ((C.v_area t).measure_preimage
      ((hb.inter he).inter (measurableSet_Ico.preimage (C.mht.sub measurable_const))).nullMeasurableSet)
    apply measure_congr
    filter_upwards [h t] with p hp
    apply propext
    have hu := Set.ext_iff.mp (C.shift_height i hs t) p
    simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq] at hu ⊢
    by_cases ha : p ∈ C.tile i ∧ C.ht p+t ∈ S
    · have hv := hp (by rw [show C.label p = i from ha.1]; exact hs ha.2)
      tauto
    tauto
  have ht : 0 < B.r i := B.band.pos.trans_le (B.large i)
  simpa only [measureReal_def,ENNReal.toReal_mul,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ht.le] using congrArg ENNReal.toReal hh

end PMix.Sectors.Board.Rows
