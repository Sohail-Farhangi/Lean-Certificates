module

public import Szemeredi.MomentsIntegrated
public import Szemeredi.MomentsRealization

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Sections


open Szemeredi.Graph (Cell coordinate field StrongRealization)
open Szemeredi.Seeds (localField le_localField localField_le)

variable {J Y : Type} [PartialOrder J] [Fintype J] [my : MeasurableSpace Y]
  {ρ ω : ProbabilityMeasure (Cell J Y)} {I T : Type*} [Fintype I] [mt : MeasurableSpace T]
  {τ : Measure T} [IsProbabilityMeasure τ]
  {K : I → Set J} {f g : I → Cell J Y × T → ℝ}


/-! ## Singular transfer for a product of local sections -/

omit [PartialOrder J] [Fintype J] in
theorem coordinate_le (Y : Type) [MeasurableSpace Y] (S : Set J) :
    field Y S ≤ (inferInstance : MeasurableSpace (Cell J Y)) :=
  localField_le _ (fun i => (measurable_pi_apply i).comap_le) _

def Local (K : I → Set J) (f : I → Cell J Y × T → ℝ) : Prop :=
  (∀ i, Measurable[(field Y (K i)).prod mt] (f i)) ∧ (∀ i z, ‖f i z‖ ≤ 1)

omit [PartialOrder J] [Fintype J] [Fintype I] in
theorem Local.meas (h : Local K f) (i : I) : Measurable (f i) := by
  refine (h.1 i).comp (show Measurable[_, (field Y (K i)).prod mt] (@id (Cell J Y × T)) from ?_)
  exact (measurable_fst.mono le_rfl (coordinate_le _ _)).prodMk measurable_snd

omit [Fintype J] [Fintype I] in
theorem local_read {Λ : Type*} {m : J → MeasurableSpace Λ} {x : Λ → Cell J Y}
    (hx : ∀ j, Measurable[localField m (Iic j)] (fun y => x y j))
    {S : Set J} (hs : IsLowerSet S) : Measurable[localField m S, field Y S] x := by
  apply measurable_iff_comap_le.mpr
  unfold field localField
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate, MeasurableSpace.comap_comp]
  exact (hx i).comap_le.trans (iSup_le fun j => iSup_le fun hj =>
    le_localField m (hs hj hi))

omit [Fintype J] [Fintype I] in
theorem Local.read {Λ : Type*} {m : J → MeasurableSpace Λ} {x : Λ → Cell J Y}
    (h : Local K f) (hx : ∀ j, Measurable[localField m (Iic j)] (fun y => x y j))
    (hs : ∀ i, IsLowerSet (K i)) (i : I) :
    Measurable[(localField m (K i)).prod mt] (fun z : Λ × T => f i (x z.1,z.2)) := by
  let _ : MeasurableSpace Λ := localField m (K i)
  let _ : MeasurableSpace (Cell J Y) := field Y (K i)
  exact (h.1 i).comp (((local_read hx (hs i)).comp measurable_fst).prodMk measurable_snd)

variable [CountablyGenerated T]

theorem hierarchical_transfer (hs : StrongRealization ρ ω) (hd : ∀ i, IsLowerSet (K i))
    (he : ∀ i D, MeasurableSet[field Y (K i)] D →
      (ω : Measure (Cell J Y)) D = (ρ : Measure (Cell J Y)) D)
    (hf : Local K f) (hg : Local K g)
    (h : block τ f =ᵐ[(ρ : Measure (Cell J Y))] block τ g) :
    block τ f =ᵐ[(ω : Measure (Cell J Y))] block τ g := by
  obtain ⟨Λ, ml, m, α, β, x, hm, cg, hi, heq, hx, hα, hβ⟩ := hs
  have href := hα.quasiMeasurePreserving.ae_eq_comp h
  have hw : (block τ f ∘ x) =ᵐ[(β : Measure Λ)] block τ g ∘ x :=
    transfer_block m cg hm hi K (fun i => heq _ (he i))
      (hf.read hx hd) (hg.read hx hd) (fun i _ => hf.2 i _) (fun i _ => hg.2 i _) href
  have hm' := measurableSet_eq_fun (block_meas τ hf.meas) (block_meas τ hg.meas)
  rw [← hβ.map_eq]
  exact (ae_map_iff hβ.measurable.aemeasurable hm').mpr hw

variable [DecidableEq J] {j : J}

/-- Replace a selected coordinate by a measurable function of that
coordinate alone. Every observation stays local to the same set. -/
def replace (j : J) (r : Y → Y) (z : Cell J Y) := Function.update z j (r (z j))

omit [PartialOrder J] [Fintype J] in
theorem replace_meas (j : J) {r : Y → Y} (hr : Measurable r) (S : Set J) :
    Measurable[field Y S, field Y S] (replace j r) := by
  apply measurable_iff_comap_le.mpr
  unfold field localField
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate, MeasurableSpace.comap_comp]
  have hm : Measurable[field Y S] (fun z : Cell J Y => z i) :=
    measurable_iff_comap_le.mpr (le_localField (coordinate Y) hi)
  apply Measurable.comap_le
  by_cases e : i = j
  · subst i
    simpa only [Function.comp_def, replace, Function.update_self] using hr.comp hm
  · simpa only [Function.comp_def, replace, Function.update_of_ne e] using hm

omit [PartialOrder J] [Fintype J] [Fintype I] [CountablyGenerated T] in
theorem Local.replace (h : Local K f) (j : J) {r : Y → Y} (hr : Measurable r) :
    Local K (fun i z => f i (Sections.replace j r z.1,z.2)) := by
  refine ⟨fun i => ?_, fun i _ => h.2 i _⟩
  let _ : MeasurableSpace (Cell J Y) := field Y (K i)
  exact (h.1 i).comp (((replace_meas j hr (K i)).comp measurable_fst).prodMk measurable_snd)

theorem redraw_transfer (hs : StrongRealization ρ ω) (hd : ∀ i, IsLowerSet (K i))
    (he : ∀ i D, MeasurableSet[field Y (K i)] D →
      (ω : Measure (Cell J Y)) D = (ρ : Measure (Cell J Y)) D)
    (hf : Local K f) {r : Y → Y} (hr : Measurable r)
    (h : block τ f =ᵐ[(ρ : Measure (Cell J Y))] block τ f ∘ replace j r) :
    block τ f =ᵐ[(ω : Measure (Cell J Y))] block τ f ∘ replace j r :=
  hierarchical_transfer hs hd he hf (hf.replace j hr) h

end Szemeredi.Moments.Sections
