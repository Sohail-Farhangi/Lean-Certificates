module

public import PCoeff.FabricTrace
public import PCoeff.FabricGaps
public import PMix.CollisionCollar
public import PMix.CollisionJoint
public import PMix.CollisionCell
public import PMix.CollisionSafe

/-! # Separating pairs by a common strip event -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}


open PMix.Variation PMix.Isolation

def collar (L : ℝ) := {p : C.Points | C.r (C.label p) < C.ht p + 2*L}

theorem collar_meas (L : ℝ) : MeasurableSet (C.collar L) :=
  measurableSet_lt ((measurable_of_countable C.r).comp C.mlabel) (C.mht.add measurable_const)

theorem collar_layer (L : ℝ) : C.Layer (C.collar L) := by
  intro p q hl ht
  simp only [collar,mem_ofPred_eq,hl,ht]

theorem collar_bound {L : ℝ} (hL : 0 < L) (hl : ∀ i, 16*L ≤ C.r i)
    [IsProbabilityMeasure ν] (hv : C.Invariant ν) : ν.real (C.collar L) ≤ 1/8 := by
  have he (i) : C.fraction (C.collar L) i ≤ 1/8 := by
    have hs : C.band (C.collar L) i ⊆ Ico (C.r i - 2*L) (C.r i) := by
      intro y hy
      have hz := C.leftMark_at hy.1
      have hh : C.r (C.label (C.leftMark i y)) < C.ht (C.leftMark i y) + 2*L := hy.2
      rw [hz.1,hz.2] at hh
      exact ⟨by linarith,hy.1.2⟩
    rw [fraction,div_le_iff₀ (C.room.pos.trans_le (C.large i))]
    apply (measureReal_mono hs (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
    rw [Real.volume_real_Ico,sub_sub_cancel,max_eq_left (by positivity)]
    linarith [hl i]
  rw [C.layer_mass hv (C.collar_meas _) (C.collar_layer _)]
  apply le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (he i)
    (show 0 ≤ C.weights ν i from measureReal_nonneg))
  rw [← Finset.mul_sum,C.total_weight,mul_one]


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

theorem vertical_joint : Measurable (fun q : C.Points × ℝ ↦ C.V.move q.2 q.1) := by
  simp only [V,RoofMap.realize_time,Equiv.refl_symm,Equiv.refl_apply]
  have h : Measurable (fun z : C.Points × ℝ ↦ z.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  exact C.up_regular.project.comp (h.fst.prodMk (h.snd.add measurable_snd))

theorem combine_moves {X : Type*} [MeasurableSpace X] (F : Motion X)
    (hm : Measurable (fun q : X × ℝ ↦ F.move q.2 q.1)) :
    Measurable (fun q : (X × X) × ℝ ↦ F.together.move q.2 q.1) := by
  have h₁ : Measurable fun q : (X × X) × ℝ ↦ (q.1.1,q.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have h₂ : Measurable fun q : (X × X) × ℝ ↦ (q.1.2,q.2) :=
    measurable_fst.snd.prodMk measurable_snd
  exact (hm.comp h₁).prodMk (hm.comp h₂)

theorem pair_joint : Measurable (fun q : C.Pair × ℝ ↦ C.V.together.move q.2 q.1) :=
  combine_moves C.V C.vertical_joint

def clash (E : Set C.Points) : Set C.Pair := {p | ¬ (p.1 ∈ E ↔ p.2 ∈ E)}

theorem clash_meas {E : Set C.Points} (hm : MeasurableSet E) :
    MeasurableSet (C.clash E) := by
  have he : C.clash E = (E ×ˢ E ∪ Eᶜ ×ˢ Eᶜ)ᶜ := by
    ext p
    simp only [clash,mem_ofPred_eq,mem_compl_iff,mem_union,mem_prod]
    tauto
  rw [he]
  exact ((hm.prod hm).union (hm.compl.prod hm.compl)).compl


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {a r : ℝ} (M : Net a)

def boxCell (i : M.Index n) : Set C.Pair :=
  {p | (C.label p.1,C.label p.2) = i.1 ∧ dist (C.ht p.1,C.ht p.2) i.2.val < a}

def Near (p q : C.Pair) (a : ℝ) := C.label p.1 = C.label q.1 ∧ C.label p.2 = C.label q.2 ∧
    |C.ht p.1 - C.ht q.1| < 2*a ∧ |C.ht p.2 - C.ht q.2| < 2*a

theorem in_cell {i : M.Index n} {p q : C.Pair} (hp : p ∈ C.boxCell M i)
    (hq : q ∈ C.boxCell M i) : C.Near p q a := by
  obtain ⟨hu,hv⟩ := Prod.mk.inj (hp.1.trans hq.1.symm)
  have hh := dist_triangle (C.ht p.1,C.ht p.2) i.2.val (C.ht q.1,C.ht q.2)
  rw [dist_comm i.2.val] at hh
  have ht := hh.trans_lt (add_lt_add hp.2 hq.2)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,← two_mul] at ht
  exact ⟨hu,hv,max_lt_iff.mp ht⟩

theorem near_two [IsFiniteMeasure ν] (hb : ∀ i, C.r i ≤ 1)
    (hm : Isolation.mass ν C.dy r < M.quota n * M.quota n)
    {s : Set C.Pair} (hs : 1/2 ≤ ν.real s) :
    ∃ p ∈ s, ∃ q ∈ s, C.Near p q a ∧ r < |C.dy p - C.dy q| := by
  have hh (p : C.Points) : C.ht p ∈ Icc (0:ℝ) 1 :=
    ⟨(C.ht_in p).1,(C.ht_in p).2.le.trans (hb _)⟩
  have hc : s ⊆ ⋃ i, C.boxCell M i := by
    intro p _
    obtain ⟨z,hz,hd⟩ := M.cover _ _ (hh p.1) (hh p.2)
    exact mem_iUnion.mpr ⟨((C.label p.1,C.label p.2),⟨z,hz⟩),rfl,hd⟩
  obtain ⟨i,p,hp,q,hq,he⟩ := Isolation.separated (M.pos _) hm ((M.cost _).trans_le hs) hc
  exact ⟨p,hp.1,q,hq.1,C.in_cell M hp.2 hq.2,he⟩


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def cost (E : Set C.Points) (L : ℝ) :=
  bill (fun t ↦ ⇑(C.V.together.move t)) (C.clash E) (2*L)

def safe (E : Set C.Points) (L k : ℝ) :=
  {p : C.Pair | p.1 ∉ C.collar L ∧ p.2 ∉ C.collar L ∧ C.cost E L p < k}

theorem safe_mass [IsProbabilityMeasure ν] [IsProbabilityMeasure C.area]
    {L k : ℝ} (hL : 0 < L) (hl : ∀ i, 16*L ≤ C.r i) (hk : 0 < k)
    (hf : ν.map Prod.fst = C.area) (hs : ν.map Prod.snd = C.area)
    (hv : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    {E : Set C.Points} (hm : MeasurableSet E)
    (hsmall : ν.real (C.clash E) * (2*L) ≤ k/4) :
    1/2 ≤ ν.real (C.safe E L k) := by
  let D := {p | k ≤ C.cost E L p}
  have hh := C.clash_meas hm
  have hD : MeasurableSet D := measurableSet_le measurable_const
    (bill_meas (T := fun t ↦ ⇑(C.V.together.move t)) C.pair_joint hh _)
  have hd : ν.real D ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hk
    rw [← mul_div_assoc,mul_one]
    exact (budget (T := fun t ↦ ⇑(C.V.together.move t))
      C.pair_joint hv hh (by positivity : 0 < 2*L) hk).trans hsmall
  let F : Set C.Pair := Prod.fst ⁻¹' C.collar L
  let G : Set C.Pair := Prod.snd ⁻¹' C.collar L
  have hmF : MeasurableSet F := (C.collar_meas _).preimage measurable_fst
  have hmG : MeasurableSet G := (C.collar_meas _).preimage measurable_snd
  have h₁ : ν.real F ≤ 1/8 := by
    rw [show F = Prod.fst ⁻¹' C.collar L from rfl,
      (show MeasurePreserving Prod.fst ν C.area from ⟨measurable_fst,hf⟩).measureReal_preimage
        (C.collar_meas L).nullMeasurableSet]
    exact C.collar_bound hL hl C.v_area
  have h₂ : ν.real G ≤ 1/8 := by
    rw [show G = Prod.snd ⁻¹' C.collar L from rfl,
      (show MeasurePreserving Prod.snd ν C.area from ⟨measurable_snd,hs⟩).measureReal_preimage
        (C.collar_meas L).nullMeasurableSet]
    exact C.collar_bound hL hl C.v_area
  have he : C.safe E L k = (F ∪ G ∪ D)ᶜ := by
    ext p
    simp [safe,F,G,D,and_assoc]
  rw [he,measureReal_compl ((hmF.union hmG).union hD),probReal_univ]
  linarith [measureReal_union_le (μ := ν) F G,measureReal_union_le (μ := ν) (F ∪ G) D]


end PMix.Fixed.Fabric.Sheet
end
