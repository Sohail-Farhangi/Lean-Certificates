module

public import Szemeredi.MomentsRestrictions

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


open Szemeredi.Graph.Hierarchy (below below_meas)
open Szemeredi.Graph (field_le coord_le)
open Sections (block Local)
variable [PartialOrder J] [Fintype J] {j : J} {p : X → Iio j → X}


/-! ## Actual parent records and input conditional means -/

theorem parent_record (h : Hierarchy ρ ω) (j : J) :
    ∃ p : X → Iio j → X, Measurable p ∧ Records ρ j p := by
  choose f hf he _ using fun i : Iio j => h.restrict j _ (le_of_lt i.property)
  refine ⟨fun x i => f i x, Measurable.of_eval hf, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact (funext hx).symm

theorem Records.transfer [MeasurableEq X]
    (hr : Records ρ j p) (h : Hierarchy ρ ω) (hp : Measurable p) : Records ω j p := by
  have hi (i : Iio j) : ∀ᵐ y ∂(ω : Measure (Cell J X)), p (y j) i = y i.val := by
    obtain ⟨f, hf, ha, hb⟩ := h.restrict j i.val (le_of_lt i.property)
    have he : MeasurableSet {x | p x i = f x} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp hp) hf
    have hv : ∀ᵐ x ∂(ρ : Measure (Cell J X)), p (x j) i = f (x j) := by
      filter_upwards [hr, ha] with x hx hg
      exact (congrFun hx i).trans hg
    have heq := (ae_map_iff (measurable_pi_apply j).aemeasurable he
      (μ := (ρ : Measure (Cell J X)))).mpr hv
    rw [h.agree j] at heq
    filter_upwards [(ae_map_iff (measurable_pi_apply j).aemeasurable he).mp heq, hb]
      with x hx hx'
    exact hx.trans hx'.symm
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

omit [Fintype J] in
theorem below_others (j : J) :
    Measurable[field X {i | i ≠ j}] (below (Y := X) j) := by
  let _ : MeasurableSpace (Cell J X) := field X {i | i ≠ j}
  exact Measurable.of_eval fun i => measurable_iff_comap_le.mpr
    (le_localField (coordinate X) (S := {i | i ≠ j}) (ne_of_lt i.property))

variable [DecidableEq J]
  {T R I : Type*} [MeasurableSpace T] [MeasurableSpace R] [Fintype I]
  {τ : Measure T} {θ : Measure R} [IsProbabilityMeasure τ] [IsProbabilityMeasure θ]
  {sample : (Iio j → X) × T → X} {K : I → Set J} {f : I → Cell J X × R → ℝ}

omit [Fintype J] [PartialOrder J] in
theorem mask_remaining (j : J) (b : X) : Measurable[field X {i | i ≠ j}] (mask j b) := by
  let _ : MeasurableSpace (Cell J X) := field X {i | i ≠ j}
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i = j
  · subst i
    simp only [mask, Function.update_self]
    exact measurable_const
  simp only [mask, Function.update_of_ne hi]
  exact measurable_iff_comap_le.mpr (le_localField (coordinate X) hi)

omit [Fintype J] in
theorem conditional_refresh (hd : D.consistent ρ)
    (hi : IndependentAt ρ j) (hp : Measurable p) (hr : Records ρ j p)
    (hs : Measurable sample) (hk : Sampler (m := MeasurableSpace.comap p inferInstance)
      (D.marg j : Measure X) τ p sample)
    (hf : Local K f) :
    (ρ : Measure (Cell J X))[block θ f | field X {i | i ≠ j}] =ᵐ[(ρ : Measure (Cell J X))]
      block (τ.prod θ) (refreshed j sample f) := by
  let b : X := Classical.choice (nonempty_of_isProbabilityMeasure (D.marg j : Measure X))
  have h : RelativeTo (ρ : Measure (Cell J X)) (coordinate X j) (field X {i | i ≠ j})
      (MeasurableSpace.comap (below (Y := X) j) inferInstance) := by
    change RelativeTo _ _ _ (Seeds.observed (below (Y := X) j))
    rw [Szemeredi.Graph.Hierarchy.below_field]
    exact hi
  have hY := field_le (Y := X) {i | i ≠ j}
  have hfr := fresh_actual (hd j) hY hp (below_meas j) h (EventuallyEq.symm hr)
  have hg := samples_of_projection hY hp.comap_le (hd j) (hd j) hk hfr
  have hg' : Samples (L := field X {i | i ≠ j}) (ρ : Measure (Cell J X)) τ
      (fun z => z j) (below j) sample := by
    intro A hA
    filter_upwards [hg A hA, hr] with x hx hz
    exact hx.trans (congrArg (fun a => ∫ t, A.indicator (1 : X → ℝ) (sample (a,t)) ∂τ) hz)
  have h₁ := sampled_condExp hY (hd j).measurable (mask_remaining j b) (below_others j)
    hs hg' ((Sections.block_meas θ hf.meas).comp (plug_meas j))
    (fun _ => Sections.block_bound hf.2 _)
  simp only [Function.comp_apply, plug_self] at h₁
  filter_upwards [h₁] with x hx
  exact hx.trans (block_refreshed b hs hf x).symm

end Szemeredi.Moments.Grid
