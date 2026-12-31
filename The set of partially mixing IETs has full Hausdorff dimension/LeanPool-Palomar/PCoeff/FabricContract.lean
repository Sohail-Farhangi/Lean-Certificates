module

public import PCoeff.FabricSync
public import PCoeff.FabricGaps
public import PMix.SlideOccurrence
public import PMix.SlideLower
public import PMix.SlideStep

/-! # A positive return contracts the label discrepancy -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

theorem before_end {α : Type*} (v : List α)
    {r : α → ℝ} (hr : ∀ j, 0 < r j) (hk : k < v.length) :
    spanLen (v.take k) r + r v[k] ≤ spanLen v r := by
  have hh := add_le_add_right (spanLen_nonneg (v.drop (k+1)) hr) (spanLen (v.take (k+1)) r)
  rw [add_zero,← spanLen_append,List.take_append_drop,List.take_succ_eq_append_getElem hk,
    spanLen_append] at hh
  simpa [spanLen] using hh

theorem contains_label (hc : 0 < c) (hl : Walk C.row l D.row)
    (hw : Widths l C.w (c • D.w)) (hr : c⁻¹ • D.r = C.r ᵥ* product ℝ l)
    {j : Fin n} (h : 0 < product ℝ l i j) :
    ∃ a, Ico a (a+c*C.r i) ⊆ D.band (unwrap C D c ⁻¹' C.tile i) j := by
  obtain ⟨k,hk,hi⟩ := List.mem_iff_getElem.mp (occurrence h)
  let b := spanLen ((itinerary l j).take k) C.r
  have hp (u) := C.room.pos.trans_le (C.large u)
  have hb : 0 ≤ b := spanLen_nonneg _ hp
  have he := before_end _ hp hk
  rw [hi,word_height,← hr,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hc,mul_add] at he
  refine ⟨c*b,fun y hy ↦ ?_⟩
  have ht : y ∈ Ico 0 (D.r j) := ⟨(mul_nonneg hc.le hb).trans hy.1,hy.2.trans_le he⟩
  refine ⟨ht,?_⟩
  have hu := D.leftMark_at ht
  exact (floor_read C D hc hl hw _ hu.1 hk (by
    rw [hu.2,hi,mem_Ico,sub_nonneg,le_inv_mul_iff₀ hc,sub_lt_iff_lt_add,inv_mul_lt_iff₀ hc,
      add_comm (C.r i),mul_add]
    exact hy)).1.trans hi

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

theorem lower (hc : 0 < c) (hl : Walk C.row l D.row)
    (hw : Widths l C.w (c • D.w)) (hr : c⁻¹ • D.r = C.r ᵥ* product ℝ l)
    {j : Fin n} (h : 0 < product ℝ l i j) (ht : D.r j ≤ 1)
    {E : Set C.Points} (he : C.tile i ⊆ E) :
    c * C.r i ≤ D.fraction (unwrap C D c ⁻¹' E) j := by
  obtain ⟨a,ha⟩ := contains_label C D hc hl hw hr h
  have hs : Ico a (a+c*C.r i) ⊆ D.band (unwrap C D c ⁻¹' E) j :=
    ha.trans fun _ hx ↦ ⟨hx.1,he hx.2⟩
  have hf : volume (D.band (unwrap C D c ⁻¹' E) j) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show D.band (unwrap C D c ⁻¹' E) j ⊆ Ico 0 (D.r j) from inter_subset_left))
  have hp := mul_pos hc (C.room.pos.trans_le (C.large i))
  have hu := measureReal_mono hs hf
  rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal hp.le] at hu
  rw [Sheet.fraction,le_div_iff₀ (D.room.pos.trans_le (D.large j))]
  exact (mul_le_of_le_one_right hp.le ht).trans hu

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory PMix.Slicing
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

variable (F : Turn C D c)
include F

theorem contract (hl : Walk C.row l D.row)
    (hw : Widths l C.w (c • D.w)) (hr : c⁻¹ • D.r = C.r ᵥ* product ℝ l)
    (hp : ∀ i j, 0 < product ℝ l i j) (ht : ∀ i, D.r i ≤ 1)
    {ε b : ℝ} (he : ε ≤ 1) (he' : ∀ i, ε ≤ c*C.r i) (hb : 0 ≤ b)
    {ν σ : Measure C.Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (hv : C.Invariant ν) (hs : C.Invariant σ)
    (hg : Gap (D.weights (ν.map (F.invert C D).symm)) (D.weights (σ.map (F.invert C D).symm)) b) :
    Gap (C.weights ν) (C.weights σ) ((1-ε)*b) := by
  intro S
  rw [C.weight_sum,C.weight_sum]
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.coe_empty,preimage_empty,
      measureReal_empty,measureReal_empty,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr he) hb
  let E := C.label ⁻¹' (S : Set (Fin n))
  obtain ⟨i,hi⟩ := hS
  have hm : MeasurableSet E := C.mlabel S.measurableSet
  have hu : C.Layer E := by
    intro p q hh _
    simp only [E,mem_preimage,hh]
  have hf : C.tile i ⊆ E := by
    intro p h
    change C.label p ∈ S
    rw [show C.label p = i from h]
    exact hi
  rw [← (F.transport_back C D ν).measureReal_preimage hm.nullMeasurableSet,
    ← (F.transport_back C D σ).measureReal_preimage hm.nullMeasurableSet]
  exact D.layer_gap (F.transport C D hv) (F.transport C D hs) hg
    (hm.preimage (Route.measurable)) (F.back_layer C D hu) he fun j ↦
      (he' i).trans (lower C D F.pos hl hw hr (hp i j) (ht j) hf)

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

variable (F : Turn C D c)
include F

theorem mark_dist {b : ℝ} (hw : ∀ i, D.w i ≤ b) (p : D.Points) :
    dist (C.read (unwrap C D c (D.mark p))) (C.read (unwrap C D c p)) ≤ c * b := by
  obtain ⟨hl,ht⟩ := D.mark_equal p
  obtain ⟨-,he,hx⟩ := F.synchronized C D hl ht
  change (C.read _).2 = (C.read _).2 at he
  have hu : (D.read (D.mark p)).1 ∈ piece D.row.top D.w (D.label p) := by
    rw [← hl]
    exact D.in_piece _
  have hv : (D.read p).1 ∈ piece D.row.top D.w (D.label p) := D.in_piece _
  rw [Prod.dist_eq,he,dist_self,Real.dist_eq,hx,abs_mul,abs_of_pos F.pos]
  refine max_le (mul_le_mul_of_nonneg_left ?_ F.pos.le)
    (mul_nonneg F.pos.le ((D.pos (D.label p)).le.trans (hw _)))
  apply le_trans _ (hw (D.label p))
  rw [abs_le]
  rw [piece,mem_Ico] at hu hv
  constructor <;> linarith

end Route
end PMix.Fixed.Fabric
end
