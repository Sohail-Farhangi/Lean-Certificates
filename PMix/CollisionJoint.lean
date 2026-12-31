module

public import PMix.CollisionCollar

/-! # Joint measurability in time and position on the fixed chart -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

theorem vertical_joint : Measurable (fun q : C.Points × ℝ ↦ C.V.move q.2 q.1) := by
  simp only [V,RoofMap.realize_time,Equiv.refl_symm,Equiv.refl_apply]
  have h : Measurable (fun z : C.Points × ℝ ↦ z.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  exact C.up_regular.project.comp (h.fst.prodMk (h.snd.add measurable_snd))

omit [NeZero n] in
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

end PMix.Sectors.Board.Rows
