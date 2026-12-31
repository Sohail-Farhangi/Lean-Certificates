module

public import PMix.GraphRect

/-! # Approximation on the square by disjoint finite unions of boxes

Doing this for arbitrary finite Borel measures also permits approximation for
several measures simultaneously, by taking their sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PMix

inductive Boxes : Set (ℝ × ℝ) → Prop
  | rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) : Boxes (A ×ˢ B)
  | join {U V} (hu : Boxes U) (hv : Boxes V) (hd : Disjoint U V) : Boxes (U ∪ V)

namespace Boxes

variable {U V K : Set (ℝ × ℝ)} {A B : Set ℝ}

theorem measurable (hu : Boxes U) : MeasurableSet U := by
  induction hu with
  | rect ha hb => exact ha.prod hb
  | join _ _ _ ihu ihv => exact ihu.union ihv

theorem diff_rect (hu : Boxes U) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Boxes (U \ (A ×ˢ B)) := by
  induction hu with
  | @rect C D hc hd =>
    have he : (C ×ˢ D) \ (A ×ˢ B) =
        ((C \ A) ×ˢ D) ∪ ((C ∩ A) ×ˢ (D \ B)) := by
      ext x
      simp only [mem_sdiff, mem_prod, mem_union, mem_inter_iff]
      tauto
    rw [he]
    exact join (rect (hc.diff ha) hd) (rect (hc.inter ha) (hd.diff hb))
      (disjoint_left.mpr fun _ hx hy ↦ hx.1.2 hy.1.2)
  | join _ _ hd ihu ihv =>
    rw [union_sdiff_distrib]
    exact join ihu ihv (hd.mono sdiff_subset sdiff_subset)

theorem union_rect (hu : Boxes U) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Boxes (U ∪ (A ×ˢ B)) := by
  simpa only [sdiff_union_self] using join (hu.diff_rect ha hb) (rect ha hb) disjoint_sdiff_left

theorem finite_union {ι : Type*} (s : Finset ι) {F G : ι → Set ℝ}
    (hF : ∀ i, MeasurableSet (F i)) (hG : ∀ i, MeasurableSet (G i)) :
    Boxes (⋃ i ∈ s, F i ×ˢ G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (rect (A := ∅) (B := ∅) MeasurableSet.empty MeasurableSet.empty)
  | insert i s _ ih =>
    simp only [Finset.set_biUnion_insert, union_comm (F i ×ˢ G i)]
    exact ih.union_rect (hF i) (hG i)

theorem between (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) :
    ∃ V, Boxes V ∧ K ⊆ V ∧ V ⊆ U := by
  choose F G hF hG h₁ h₂ h using
    fun x : K ↦ isOpen_prod_iff.mp hU x.val.1 x.val.2 (hsub x.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x ↦ F x ×ˢ G x)
    (fun x ↦ (hF x).prod (hG x)) (fun x hx ↦ mem_iUnion.mpr
      ⟨⟨x,hx⟩,h₁ ⟨x,hx⟩,h₂ ⟨x,hx⟩⟩)
  exact ⟨_, finite_union s (fun i ↦ (hF i).measurableSet) (fun i ↦ (hG i).measurableSet),
    hs, iUnion₂_subset fun i _ ↦ h i⟩

theorem approx (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (hU : MeasurableSet U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V, Boxes V ∧ ν.real (U \ V) < ε ∧ ν.real (V \ U) < ε := by
  have he := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨K,hK,hc,hh⟩ := hU.exists_isCompact_sdiff_lt (measure_ne_top ν _) he
  obtain ⟨W,hW,ho,_,hw⟩ := hU.exists_isOpen_sdiff_lt (measure_ne_top ν _) he
  obtain ⟨V,hV,hKV,hVW⟩ := between hc ho (hK.trans hW)
  exact ⟨V,hV, (measureReal_mono (sdiff_subset_sdiff_right hKV)).trans_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hh),
    (measureReal_mono (sdiff_subset_sdiff_left hVW)).trans_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hw)⟩

end Boxes
end PMix
