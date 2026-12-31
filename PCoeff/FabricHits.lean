module

public import PCoeff.FabricMisfit
public import PMix.AccessBase
public import PMix.AccessHits
public import PMix.AccessMisfit

/-! # Uniform visits and displacement tests within a tower -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def Visits (N : ℝ) :=
  ∀ p : C.Points, ∀ i : Fin (n+1), ∃ t ∈ Icc 0 N,
    C.label (C.V.move t p) = i ∧ C.ht (C.V.move t p) = 0

theorem next_base (p : C.Points) (hb : ∀ i, C.r i ≤ 1) :
    ∃ t ∈ Icc (0:ℝ) 1, C.ht (C.V.move t p) = 0 := by
  let t := C.r (C.label p)-C.ht p
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (C.ht_in p).2.le,
    (sub_le_self _ (C.ht_in p).1).trans (hb _)⟩
  refine ⟨t,ht,?_⟩
  let q := C.upMap.base p.val.1
  have h0 : (0:ℝ) ∈ Ico 0 (C.r q.val.1) := ⟨le_rfl,C.room.pos.trans_le (C.large _)⟩
  have he : C.V.move t p = (⟨(q,0),h0⟩ : C.Points) := by
    conv_lhs => arg 2; rw [← C.put_inside p]
    rw [C.up,show p.val.2+t = C.r p.val.1.val.1 + 0 by
        rw [add_zero]; exact add_sub_cancel _ _,C.put_over]
    rw [← C.enter]
    exact C.put_inside (⟨(q,0),h0⟩ : C.Points)
  rw [he]
  rfl


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {N t : ℝ}

theorem visited {p : C.Points} {d : ℝ}
    (hl : C.Layer E) {i : Fin (n+1)} (hi : C.label p = i) (hy : C.ht p = 0)
    (ht : d ∈ C.band E i) : C.V.move d p ∈ E := by
  have hx : C.ht p + d ∈ Ico 0 (C.r (C.label p)) := by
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

theorem hits_ge (hv : C.Visits N) (hb : ∀ i, C.r i ≤ 1)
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


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

theorem misfit_eq (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) :
    C.misfit E i L u v = C.segmentHits (C.leftMark i u) (C.fault E (v-u)) L := by
  ext t
  simp only [misfit,ink,segmentHits,fault,mem_ofPred_eq,leftMark,C.up,
    show u+t+(v-u) = v+t by ring]

theorem misfit_swap (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) :
    C.misfit E i L u v = C.misfit E i L v u := by
  ext t
  simp only [misfit,mem_ofPred_eq]
  tauto

theorem displacement {E : Set C.Points} {L a k b : ℝ}
    (h : ∀ t, b < t → t < 4*a → ∀ p, 2*k ≤ volume.real (C.segmentHits p (C.fault E t) L)) :
    C.Displaced E L a k b := by
  intro i u v _ _ _ _ hl hu
  rcases le_total v u with hv|hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hv)] at hl hu
    rw [C.misfit_swap,C.misfit_eq]
    exact h _ hl hu _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv)] at hl hu
  rw [C.misfit_eq]
  exact h _ hl hu _

theorem hits_mono (p : C.Points) (E : Set C.Points) {s t : ℝ} (hst : s ≤ t) :
    volume.real (C.segmentHits p E s) ≤ volume.real (C.segmentHits p E t) :=
  measureReal_mono (fun _ h ↦ ⟨⟨h.1.1,h.1.2.trans_le hst⟩,h.2⟩) (C.hits_finite _ _ _)


end PMix.Fixed.Fabric.Sheet
end
