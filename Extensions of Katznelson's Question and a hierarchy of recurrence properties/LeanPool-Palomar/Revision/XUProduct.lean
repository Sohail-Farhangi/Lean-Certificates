module
public import Revision.XUTotal

/-! A dichotomy for the section masses in an invariant set with ergodic base. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {T : System X} {S : System Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

theorem zero_one (hs : S.ErgodicLaw ν) (ht : T.InvariantLaw μ)
    {A : Set (Y × X)} (ha : MeasurableSet A) (he : Prod.map (S 1) (T 1) ⁻¹' A = A)
    (h : ∀ᵐ y ∂(ν:Measure Y), EventuallyEmptyOrUniv (Prod.mk y ⁻¹' A) (ae (μ:Measure X))) :
    EventuallyEmptyOrUniv A (ae ((ν : Measure Y).prod (μ : Measure X))) := by
  let D := {y : Y | (μ:Measure X) (Prod.mk y ⁻¹' A) = 0}
  have hm : MeasurableSet D := measurableSet_eq_fun
    (measurable_measure_prodMk_left ha) measurable_const
  have hD : S 1 ⁻¹' D = D := by
    ext y
    change ((μ:Measure X) (Prod.mk (S 1 y) ⁻¹' A) = 0) ↔ (μ:Measure X) (Prod.mk y ⁻¹' A) = 0
    rw [← (ht 1).measure_preimage (ha.preimage measurable_prodMk_left).nullMeasurableSet,
      show T 1 ⁻¹' (Prod.mk (S 1 y) ⁻¹' A) = Prod.mk y ⁻¹' A from
        congrArg (fun E => Prod.mk y ⁻¹' E) he]
  have hd := hs.generator.aeconst_set hm.nullMeasurableSet (by rw [hD])
  rw [eventuallyEmptyOrUniv_iff'] at hd ⊢
  rw [ae_eq_empty,ae_eq_univ,Measure.prod_apply ha,Measure.prod_apply ha.compl]
  rcases hd with hd|hd
  · right
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left ha.compl)).mpr
    filter_upwards [h,hd] with y hy h'
    rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ] at hy
    exact hy.resolve_left (by simpa [D] using h')
  left
  apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left ha)).mpr
  filter_upwards [hd] with y hy
  simpa [D] using hy


end Katznelson.ZeroCase.Sections
end
