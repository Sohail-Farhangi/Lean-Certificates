module

public import Szemeredi.MomentsFaceFresh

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


open Szemeredi.Graph.Hierarchy (below below_meas)
open Sections (Local block)


variable [PartialOrder J] {ρ : ProbabilityMeasure (Cell J X)}
  {T R I : Type*} [MeasurableSpace T] [MeasurableSpace R] [Fintype I]
  {τ : Measure T} {θ : Measure R} [IsProbabilityMeasure τ] [IsProbabilityMeasure θ]
  {sample : (Iio j → X) × T → X} {K : I → Set J} {f : I → Cell J X × R → ℝ}

/-! ## The integrated product after eliminating the current maximal node -/

def fresh (j : J) (sample : (Iio j → X) × T → X) (a : Cell J X × T) :=
  Function.update a.1 j (sample (below j a.1, a.2))

def refreshed (j : J) (sample : (Iio j → X) × T → X)
    (f : I → Cell J X × R → ℝ) (i : I) (a : Cell J X × T × R) :=
  f i (fresh j sample (a.1,a.2.1),a.2.2)

omit [Fintype J] in
theorem fresh_local {S : Set J} (hS : IsLowerSet S) (hs : Measurable sample) :
    Measurable[(field X (S \ {j})).prod inferInstance, field X S] (fresh j sample) := by
  let _ : MeasurableSpace (Cell J X) := field X (S \ {j})
  apply measurable_iff_comap_le.mpr
  unfold field localField
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate, MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  by_cases e : i = j
  · subst i
    have hb : Measurable[field X (S \ {j})] (below (Y := X) j) := by
      refine Measurable.of_eval fun i => ?_
      exact measurable_iff_comap_le.mpr (le_localField (coordinate X)
        (show i.val ∈ S \ {j} from ⟨hS (le_of_lt i.property) hi, ne_of_lt i.property⟩))
    simp only [Function.comp_def, fresh, Function.update_self]
    exact hs.comp ((hb.comp measurable_fst).prodMk measurable_snd)
  · have hm : Measurable[field X (S \ {j})] (fun z : Cell J X => z i) :=
      measurable_iff_comap_le.mpr (le_localField (coordinate X)
        (show i ∈ S \ {j} from ⟨hi, e⟩))
    simp only [Function.comp_def, fresh, Function.update_of_ne e]
    exact hm.comp measurable_fst

omit [Fintype J] [Fintype I] in
theorem refreshed_local (hs : Measurable sample) (hf : Local K f)
    (hl : ∀ i, IsLowerSet (K i)) :
    Local (fun i => K i \ {j}) (refreshed j sample f) := by
  refine ⟨fun i => ?_, fun i _ => hf.2 i _⟩
  let _ : MeasurableSpace (Cell J X) := field X (K i \ {j})
  have h := fresh_local (hl i) hs
  have hm : Measurable (fun z : Cell J X × T × R => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let _ : MeasurableSpace (Cell J X) := field X (K i)
  exact (hf.1 i).comp ((h.comp hm).prodMk (measurable_snd.comp measurable_snd))

omit [Fintype J] in
theorem block_refreshed (b : X) (hs : Measurable sample) (hf : Local K f) (x : Cell J X) :
    block (τ.prod θ) (refreshed j sample f) x =
      sampledMean τ (mask j b) (below j) sample (block θ f ∘ plug j) x := by
  let u (t : T × R) := (fresh j sample (x,t.1),t.2)
  have hm : Measurable u := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_snd
    by_cases e : i = j
    · subst i
      simp only [fresh, Function.update_self]
      exact hs.comp (measurable_const.prodMk measurable_fst)
    · simp only [fresh, Function.update_of_ne e]
      exact measurable_const
  have hi : Integrable (fun y => ∏ i, f i (u y)) (τ.prod θ) :=
    Integrable.of_bound ((Sections.prod_meas _ hf.meas).comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => Sections.prod_bound _ fun i => hf.2 i _)
  change (∫ y, ∏ i, f i (u y) ∂τ.prod θ) = _
  rw [integral_prod _ hi]
  simp only [sampledMean, Function.comp_apply, plug_mask]
  rfl

end Szemeredi.Moments.Grid
