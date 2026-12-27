module
public import Revision.XUBound
public import Revision.XUSupport

/-! In a product invariant set almost all sections have totally bounded orbits in the measure algebra. -/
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

theorem section_orbit [MeasureTheory.IsSeparable (μ:Measure X)] (ht : T.InvariantLaw μ)
    (hs : S.InvariantLaw ν) {A : Set (Y × X)} (ha : MeasurableSet A)
    (he : Prod.map (S 1) (T 1) ⁻¹' A = A) :
    ∀ᵐ y ∂(ν:Measure Y), TotallyBounded
      (Set.range (fun n => lift ht n (sectionAt μ ha y))) := by
  let f : Y → Completion (Space μ) := fun y => sectionAt μ ha y
  have hh (n : ℤ) (y : Y) : f y = lift ht n (f (S n y)) := by
    have h : Prod.map (S n) (T n) ⁻¹' A = A := System.invariant_set (T:=S.prod T) he n
    have k : sectionAt μ ha y = back ht n (sectionAt μ ha (S n y)) := by
      apply Subtype.ext
      exact congrArg (fun E => Prod.mk y ⁻¹' E) h.symm
    simp only [f,lift_map,k]
  have pos (m : ℕ) := positive_balls μ ν ha (show 0 < 1 / ((m:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr pos] with y hy
  apply bounded (T:=lift ht) (fun n => (iso ht n).completion_map) hs f hh y
  · intro ε
    simp only [f,Completion.dist_eq]
    exact measurable_ball ha _ _
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  simp only [f,Completion.dist_eq]
  exact (hy m).trans_le (measure_mono (fun _ hx => lt_trans hx hm))

end Katznelson.ZeroCase.Sections
end
