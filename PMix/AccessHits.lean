module

public import PMix.AccessBand
public import PMix.AccessBase

/-! # An entire band contributes to every orbit segment -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {N t : ℝ}

theorem visited {p : C.Points} {d : ℝ}
    (hl : C.Layer E) {i : Fin (n+1)} (hi : C.label p = i) (hy : C.ht p = 0)
    (ht : d ∈ C.band E i) : C.V.move d p ∈ E := by
  have hx : C.ht p + d ∈ Ico 0 (B.r (C.label p)) := by
    rw [hy,zero_add,hi]
    exact ht.1
  obtain ⟨ha,hb⟩ := C.rise p d hx
  rw [hy,zero_add] at hb
  obtain ⟨hu,hv⟩ := C.leftMark_at ht.1
  exact (hl _ _ (ha.trans (hi.trans hu.symm)) (hb.trans hv.symm)).mpr ht.2

def segmentHits (p : C.Points) (E : Set C.Points) (t : ℝ) :=
  {s | s ∈ Ico (0:ℝ) t ∧ C.V.move s p ∈ E}

theorem hits_finite (p : C.Points) (E : Set C.Points) (t : ℝ) :
    volume (C.segmentHits p E t) ≠ ⊤ :=
  ne_top_of_le_ne_top (show volume (Ico (0:ℝ) t) ≠ ⊤ by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono fun _ h ↦ h.1)

theorem hits_ge (hv : C.Visits N) (hb : ∀ i, B.r i ≤ 1)
    (ht : 0 ≤ t) (hl : C.Layer E) (p : C.Points) (i : Fin (n+1)) :
    volume.real (C.band (C.core E t) i) ≤
      volume.real (C.segmentHits p (C.fault E t) (N+1)) := by
  obtain ⟨s,hs,hi,hy⟩ := hv p i
  let H := C.segmentHits p (C.fault E t) (N+1)
  have hV : volume ((fun d ↦ s+d) ⁻¹' H) = volume H := measure_preimage_add volume s H
  change _ ≤ volume.real H
  rw [measureReal_def (μ := volume) (s := H),← hV]
  apply measureReal_mono _ (hV.trans_ne (C.hits_finite _ _ _))
  intro d hd
  refine ⟨⟨add_nonneg hs.1 hd.1.1,
    add_lt_add_of_le_of_lt hs.2 (hd.1.2.trans_le (hb i))⟩,?_⟩
  rw [C.V.add]
  exact (C.visited (C.core_layer hl ht) hi hy hd).1

end PMix.Sectors.Board.Rows
