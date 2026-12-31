module

public import PCoeff.FabricSnapshots
public import PMix.SlideFraction
public import PMix.SlideDiscrepancy
public import PMix.SlideMark

/-! # Layer masses and probability discrepancies -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

def fraction (E : Set C.Points) (i : Fin k) := volume.real (C.band E i) / C.r i

theorem fraction_le (E : Set C.Points) (i : Fin k) : C.fraction E i ≤ 1 := by
  have hp := C.room.pos.trans_le (C.large i)
  rw [fraction,div_le_iff₀ hp,one_mul]
  apply (measureReal_mono (show C.band E i ⊆ Ico 0 (C.r i) from inter_subset_left)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
  simp [Real.volume_real_Ico,hp.le]

theorem layer_mass [IsFiniteMeasure ν] (h : C.Invariant ν) {E : Set C.Points}
    (hm : MeasurableSet E) (he : C.Layer E) :
    ν.real E = ∑ i, C.fraction E i * C.weights ν i := by
  rw [C.split_real hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh := C.uniform_height (S := C.band E i) h i inter_subset_left (C.band_meas hm i)
  rw [C.band_eq he i] at hh
  rw [fraction,weights,div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ (C.room.pos.trans_le
    (C.large i)).ne']


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν σ : Measure C.Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {ε b : ℝ}

open PMix.Slicing

theorem weight_gap_one : Gap (C.weights ν) (C.weights σ) 1 := by
  intro S
  rw [C.weight_sum,C.weight_sum]
  exact (sub_le_self _ measureReal_nonneg).trans
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

theorem layer_gap (hv : C.Invariant ν) (hs : C.Invariant σ)
    (hg : Gap (C.weights ν) (C.weights σ) b)
    {E : Set C.Points} (hm : MeasurableSet E) (he : C.Layer E)
    (hε : ε ≤ 1) (hp : ∀ i, ε ≤ C.fraction E i) :
    ν.real E - σ.real E ≤ (1-ε)*b := by
  rw [C.layer_mass hv hm he,C.layer_mass hs hm he]
  exact hg.contract C.total_weight C.total_weight hε hp (C.fraction_le E)


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

def mark (p : C.Points) := C.leftMark (C.label p) (C.ht p)

theorem mark_equal (p : C.Points) :
    C.label (C.mark p) = C.label p ∧ C.ht (C.mark p) = C.ht p :=
  C.leftMark_at (C.ht_in p)

theorem mark_meas : Measurable C.mark := by
  rw [show C.mark = (fun z : ℝ × ℝ ↦ C.put z.1 z.2) ∘
    (fun p ↦ (C.L (C.label p),C.ht p)) from rfl]
  exact C.mput.comp (((measurable_of_countable C.L).comp C.mlabel).prodMk C.mht)

theorem mark_layer (s : Set C.Points) : C.Layer (C.mark ⁻¹' s) := by
  intro p q hl ht
  simp only [mem_preimage,mark,hl,ht]


end PMix.Fixed.Fabric.Sheet
end
