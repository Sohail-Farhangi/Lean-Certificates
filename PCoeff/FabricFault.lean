module

public import PCoeff.FabricCollision
public import PMix.AccessFault
public import PMix.AccessBand
public import PMix.CollisionInk

/-! # Loss at the seams and safe band extraction -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet n) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def fault (E : Set C.Points) (t : ℝ) := {p | ¬ (p ∈ E ↔ C.V.move t p ∈ E)}
def core (E : Set C.Points) (t : ℝ) :=
  C.fault E t ∩ {p | C.ht p+t < C.r (C.label p)}
def loss (t : ℝ) := {p | C.r (C.label p) ≤ C.ht p+t}

theorem mfault {E : Set C.Points} (he : MeasurableSet E) (t : ℝ) :
    MeasurableSet (C.fault E t) :=
  (C.clash_meas he).preimage (measurable_id.prodMk (C.vertical_meas t))

theorem mcore {E : Set C.Points} (he : MeasurableSet E) (t : ℝ) :
    MeasurableSet (C.core E t) :=
  (C.mfault he t).inter (measurableSet_lt (C.mht.add measurable_const)
    ((measurable_of_countable C.r).comp C.mlabel))

theorem mloss (t : ℝ) : MeasurableSet (C.loss t) :=
  measurableSet_le ((measurable_of_countable C.r).comp C.mlabel) (C.mht.add measurable_const)

theorem loss_layer (t : ℝ) : C.Layer (C.loss t) := by
  intro p q hl hy
  simp only [loss,mem_ofPred_eq,hl,hy]

theorem core_layer {E : Set C.Points} (he : C.Layer E) {t : ℝ} (ht : 0 ≤ t) :
    C.Layer (C.core E t) := by
  intro p q hl hy
  have hs := he p q hl hy
  have ha : C.ht p + t < C.r (C.label p) ↔ C.ht q + t < C.r (C.label q) := by rw [hl,hy]
  change (p ∈ C.fault E t ∧ C.ht p + t < C.r (C.label p)) ↔
    (q ∈ C.fault E t ∧ C.ht q + t < C.r (C.label q))
  rw [ha]
  apply and_congr_left
  intro h
  have hp := C.rise p t ⟨add_nonneg (C.ht_in p).1 ht,ha.mpr h⟩
  have hq := C.rise q t ⟨add_nonneg (C.ht_in q).1 ht,h⟩
  have hv := he _ _ (hp.1.trans (hl.trans hq.1.symm))
    (hp.2.trans ((congrArg (· + t) hy).trans hq.2.symm))
  simp only [fault,mem_ofPred_eq,hs,hv]


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet n) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable [IsProbabilityMeasure C.area] {δ ε t : ℝ} {E : Set C.Points}

theorem small_layer (hm : MeasurableSet E) (he : C.Layer E)
    (h : ∀ i, C.fraction E i ≤ ε) : C.area.real E ≤ ε := by
  rw [C.layer_mass C.v_area hm he]
  apply le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (h i) (show 0 ≤ C.weights C.area i from measureReal_nonneg))
  rw [← Finset.mul_sum,C.total_weight,mul_one]

theorem large_band (hm : MeasurableSet E) (he : C.Layer E) (h : ε < C.area.real E)
    (hr : ∀ i, δ ≤ C.r i) (hb : 0 < ε) :
    ∃ i, ε * δ < volume.real (C.band E i) := by
  by_contra! hn
  apply h.not_ge (C.small_layer hm he fun i ↦ ?_)
  rw [fraction,div_le_iff₀ (C.room.pos.trans_le (C.large i))]
  exact (hn i).trans (mul_le_mul_of_nonneg_left (hr i) hb.le)

theorem small_loss (hr : ∀ i, δ ≤ C.r i) (hb : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε * δ) : C.area.real (C.loss t) ≤ ε := by
  apply C.small_layer (C.mloss _) (C.loss_layer _)
  intro i
  rw [fraction,div_le_iff₀ (C.room.pos.trans_le (C.large i))]
  have hs : C.band (C.loss t) i ⊆ Ico (C.r i-t) (C.r i) := by
    intro y hy
    have hz := C.leftMark_at hy.1
    have hh : C.r (C.label (C.leftMark i y)) ≤ C.ht (C.leftMark i y) + t := hy.2
    rw [hz.1,hz.2] at hh
    exact ⟨by linarith,hy.1.2⟩
  apply (measureReal_mono hs (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
  rw [Real.volume_real_Ico,sub_sub_cancel,max_eq_left ht]
  exact hu.trans (mul_le_mul_of_nonneg_left (hr i) hb.le)

theorem core_band (hm : MeasurableSet E) (he : C.Layer E)
    (hr : ∀ i, δ ≤ C.r i) (hb : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε * δ) (h : 2*ε < C.area.real (C.fault E t)) :
    ∃ i, ε * δ < volume.real (C.band (C.core E t) i) := by
  have hs : C.fault E t ⊆ C.core E t ∪ C.loss t := by
    intro p hp
    exact (lt_or_ge (C.ht p + t) (C.r (C.label p))).imp (fun a ↦ ⟨hp,a⟩) id
  have hh := (measureReal_mono (μ := C.area) hs).trans (measureReal_union_le _ _)
  exact C.large_band (C.mcore hm _) (C.core_layer he ht)
    (by linarith [C.small_loss hr hb ht hu]) hr hb


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet n) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ}

def ink (E : Set C.Points) (i : Fin n) (y : ℝ) : Prop := C.leftMark i y ∈ E

theorem ink_at (he : C.Layer E) {p : C.Points} (hp : p ∉ C.collar L)
    {s : ℝ} (hs : s ∈ Ico 0 (2*L)) :
    (C.V.move s p ∈ E ↔ C.ink E (C.label p) (C.ht p+s)) := by
  have hu : C.ht p + 2*L ≤ C.r (C.label p) := le_of_not_gt hp
  have hy : C.ht p+s ∈ Ico 0 (C.r (C.label p)) :=
    ⟨add_nonneg (C.ht_in p).1 hs.1,(add_lt_add_right hs.2 _).trans_le hu⟩
  have hm := C.leftMark_at hy
  have hv := C.rise p s hy
  exact he _ _ (hv.1.trans hm.1.symm) (hv.2.trans hm.2.symm)

def errors (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :=
  (fun t ↦ d+t) ⁻¹' (Prod.mk p ⁻¹' tube (fun t ↦ ⇑(C.V.together.move t)) (C.clash E) (2*L))

theorem errors_finite (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :
    volume (C.errors E L p d) ≠ ⊤ := by
  rw [errors,measure_preimage_add]
  apply ne_top_of_le_ne_top (show volume (Ico (0:ℝ) (2*L)) ≠ ⊤ by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  exact measure_mono fun _ h ↦ h.1

theorem errors_mass (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :
    volume.real (C.errors E L p d) = C.cost E L p := by
  rw [measureReal_def,errors,measure_preimage_add]
  rfl


end PMix.Fixed.Fabric.Sheet
end
