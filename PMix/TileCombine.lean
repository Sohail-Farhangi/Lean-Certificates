module

public import PMix.TileCaptured
public import PMix.TileHeavy

/-! # Combining a phase net with the phase of the return -/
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


theorem capture_from {r η : ℝ} {u H : C.Points → ℂ} (hu : ∀ x, ‖u x‖ = 1)
    (hH : IsPhase H) (hh : ∀ p q, C.label p = C.label q → C.ht p = C.ht q → H p = H q)
    {s : Finset UnitPhases}
    (hs : ∀ z : ℂ, ‖z‖ = 1 → ∃ c ∈ s, ‖z-c.val‖ < r)
    {F : ↥s → Set C.Points} (hf : ∀ i, MeasurableSet (F i) ∧ C.Layer (F i))
    {Z : Set C.Points} (hZ : C.area.real Z < η)
    (hp : ∀ p ∉ Z, ∀ i : ↥s, p ∈ F i ↔ ‖u p-i.val.val‖ < r) :
    C.Captured r η (fun p ↦ u p * H p) := by
  intro c
  let E (i : ↥s) := F i ∩ {p | ‖i.val.val * H p-c‖ < 2*r}
  have close (p : C.Points) (i : ↥s) (hi : ‖u p-i.val.val‖ < r) :
      ‖u p * H p - i.val.val * H p‖ < r := by
    rw [← sub_mul,norm_mul,hH.2,mul_one]; exact hi
  refine ⟨⋃ i, E i,Z,MeasurableSet.iUnion (fun i ↦ (hf i).1.inter
    (measurableSet_lt ((measurable_const.mul hH.1).sub measurable_const).norm
      measurable_const)),?_,hZ,?_,?_⟩
  · intro p q hl ht
    simp only [mem_iUnion,E,mem_inter_iff,mem_ofPred]
    exact exists_congr fun i ↦ and_congr ((hf i).2 p q hl ht) (by rw [hh p q hl ht])
  · intro p h
    change ‖u p * H p-c‖ < r at h
    by_cases h₀ : p ∈ Z
    · exact Or.inr h₀
    obtain ⟨i,hi,hc⟩ := hs (u p) (hu p)
    let j : ↥s := ⟨i,hi⟩
    refine Or.inl (mem_iUnion.mpr ⟨j,(hp p h₀ j).mpr hc,?_⟩)
    change ‖j.val.val * H p-c‖ < 2*r
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u p * H p) _).trans_lt (add_lt_add ?_ h)
    rw [norm_sub_rev]; exact close p j hc
  · rintro p ⟨h,ht⟩
    by_contra hn
    obtain ⟨i,hi,hc⟩ := mem_iUnion.mp h
    change ‖i.val.val * H p-c‖ < 2*r at hc
    change 3*r ≤ ‖u p * H p-c‖ at ht
    apply not_lt.mpr ht
    exact (norm_sub_le_norm_sub_add_norm_sub _ (i.val.val * H p) _).trans_lt
      ((add_lt_add (close p i ((hp p hn i).mp hi)) hc).trans_eq (by ring))

end PMix.Sectors.Board.Rows
