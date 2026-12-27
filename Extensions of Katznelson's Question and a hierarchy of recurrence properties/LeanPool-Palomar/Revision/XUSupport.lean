module
public import Revision.XUAction

/-! Almost every section has positive mass in each ball, by separability of the measure algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

def sectionAt (μ : ProbabilityMeasure X) {A : Set (Y × X)} (h : MeasurableSet A) (y : Y) :
    Space μ := ⟨Prod.mk y ⁻¹' A,h.preimage measurable_prodMk_left⟩

theorem measurable_ball {A : Set (Y × X)} (h : MeasurableSet A)
    (U : Space μ) (ε : ℝ) : MeasurableSet {y | dist (sectionAt μ h y) U < ε} := by
  have hm := measurable_measure_prodMk_left (ν:=(μ : Measure X))
    (h.symmDiff (U.2.preimage (show Measurable (@Prod.snd Y X) from measurable_snd)))
  exact measurableSet_lt hm.ennreal_toReal measurable_const

theorem positive_balls (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [MeasureTheory.IsSeparable (μ:Measure X)] {A : Set (Y × X)} (h : MeasurableSet A)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ y ∂(ν:Measure Y), 0 < (ν:Measure Y) {z | dist (sectionAt μ h z) (sectionAt μ h y) < ε} := by
  obtain ⟨D,hc,hd⟩ := exists_countable_measureDense (μ:Measure X)
  have : Countable D := hc.to_subtype
  let B (i : D) : Space μ := ⟨i.val,hd.measurable _ i.property⟩
  let V (i : D) := {z | dist (sectionAt μ h z) (B i) < ε/2}
  have hh (i : D) : ∀ᵐ y ∂(ν:Measure Y), y ∈ V i → 0 < (ν:Measure Y) (V i) := by
    by_cases e : (ν:Measure Y) (V i) = 0
    · have he' : ∀ᵐ y ∂(ν:Measure Y), y ∉ V i := by simpa [ae_iff] using e
      exact he'.mono (fun _ h h' => (h h').elim)
    exact Eventually.of_forall (fun _ _ => pos_iff_ne_zero.mpr e)
  filter_upwards [ae_all_iff.mpr hh] with y hy
  obtain ⟨U,hu,ht⟩ := hd.approx _ (sectionAt μ h y).2 (measure_ne_top _ _) _ (half_pos he)
  let i : D := ⟨U,hu⟩
  have hi : dist (sectionAt μ h y) (B i) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal ht
  apply lt_of_lt_of_le (hy i hi) (measure_mono ?_)
  intro z hz
  change dist (sectionAt μ h z) (B i) < ε/2 at hz
  exact (dist_triangle_right (sectionAt μ h z) (sectionAt μ h y) (B i)).trans_lt (by linarith)


end Katznelson.ZeroCase.Sections
end
