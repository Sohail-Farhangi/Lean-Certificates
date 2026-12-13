module

public import Szemeredi.MomentsReferenceDraw
public import Szemeredi.MomentsExtended
public import Szemeredi.MomentsSectionTransfer
public import Szemeredi.ArrayRealization

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {Ω : Type*} [mo : MeasurableSpace Ω] {μ : Measure Ω}
  {J X : Type} [DecidableEq J] [Fintype J] [mx : MeasurableSpace X]
  {z : Ω → Pair J X} {j i : J}


/-! ## Splitting off the maximal active node of a finite graph -/

def mask (j : J) (b : X) (x : Cell J X) := Function.update x j b

omit [Fintype J] in
theorem mask_meas (j : J) (b : X) : Measurable (mask j b) := by
  refine Measurable.of_eval fun i => ?_
  by_cases e : i = j
  · subst i
    simp only [mask, Function.update_self]
    exact measurable_const
  · simp only [mask, Function.update_of_ne e]
    exact measurable_pi_apply _

def plug (j : J) (x : Cell J X × X) : Cell J X := Function.update x.1 j x.2

omit [Fintype J] in
theorem plug_meas (j : J) : Measurable (plug (X := X) j) := by
  refine Measurable.of_eval fun i => ?_
  by_cases e : i = j
  · subst i
    simp only [plug, Function.update_self]
    exact measurable_snd
  · simp only [plug, Function.update_of_ne e]
    exact (measurable_pi_apply i).comp measurable_fst

omit [Fintype J] mx in
theorem plug_mask (j : J) (b : X) (x : Cell J X) (a : X) :
    plug j (mask j b x, a) = Function.update x j a := by
  simp [plug, mask]

omit [Fintype J] mx in
theorem plug_self (j : J) (b : X) (x : Cell J X) :
    plug j (mask j b x, x j) = x := by
  rw [plug_mask, Function.update_eq_self]

omit [Fintype J] mo in
theorem off_meas (hi : i ≠ j) :
    Measurable[oldOthers z j] (oldAt z i) ∧ Measurable[bothOthers z j] (newAt z i) := by
  have he {A : Set X} (ha : MeasurableSet A) :
      ∃ a : Box j X, Szemeredi.Graph.box a.val = (fun x => x i) ⁻¹' A := by
    let a : Box j X :=
      ⟨fun k => if k = i then A else univ, by
        intro k; split <;> [exact ha; exact MeasurableSet.univ], by simp [hi.symm]⟩
    refine ⟨a, ?_⟩
    ext x
    constructor
    · intro hx
      simpa [a] using hx i
    · intro hx k
      by_cases e : k = i
      · subst k; simpa [a] using hx
      · simp [a,e]
  constructor
  · intro A hA
    obtain ⟨a, ha⟩ := he hA
    have h := old_meas (z := z) a
    rw [old, ha] at h
    exact h
  · intro A hA
    obtain ⟨a, ha⟩ := he hA
    have h := both_meas (z := z) (Box.full j X) a
    rw [both, old, Box.full_box, preimage_univ, univ_inter, ha] at h
    exact h

omit mo [Fintype J] in
theorem mask_old (j : J) (b : X) :
    Measurable[oldOthers z j] (mask j b ∘ Prod.fst ∘ z) := by
  let _ : MeasurableSpace Ω := oldOthers z j
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases e : i = j
  · subst i
    simp only [Function.comp_apply, mask, Function.update_self]
    exact measurable_const
  · simp only [Function.comp_apply, mask, Function.update_of_ne e]
    exact (off_meas e).1

omit mo [Fintype J] in
theorem mask_both (j : J) (b : X) :
    Measurable[bothOthers z j] (mask j b ∘ Prod.snd ∘ z) := by
  let _ : MeasurableSpace Ω := bothOthers z j
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases e : i = j
  · subst i
    simp only [Function.comp_apply, mask, Function.update_self]
    exact measurable_const
  · simp only [Function.comp_apply, mask, Function.update_of_ne e]
    exact (off_meas e).2

omit mo in
theorem old_mask_le (j : J) (b : X) :
    oldOthers z j ≤ MeasurableSpace.comap (mask j b ∘ Prod.fst ∘ z) inferInstance := by
  apply generateFrom_le
  rintro _ ⟨a,rfl⟩
  refine ⟨_, a.measurable, ?_⟩
  ext t
  change (∀ i, mask j b (z t).1 i ∈ a.val i) ↔ ∀ i, (z t).1 i ∈ a.val i
  apply forall_congr'
  intro i
  by_cases e : i = j
  · subst i; simp [a.skip]
  · simp [mask, e]

omit mo in
theorem old_field (j : J) :
    oldOthers z j = (field X {i | i ≠ j}).comap (Prod.fst ∘ z) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨a, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [Szemeredi.Graph.box, ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases e : i = j
    · subst i; simp [a.skip]
    · exact le_localField (coordinate X) (S := {i | i ≠ j}) e _ ⟨_, a.meas i, rfl⟩
  · unfold field localField
    simp only [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rw [coordinate, MeasurableSpace.comap_comp]
    exact (off_meas hi).1.comap_le

end Szemeredi.Moments.Grid
