module
public import Revision.XKZSymmetric

/-! Kříž's near-half independent-set conclusion as recalled in §1.1.
The density is an actual symmetric limit. The cited existence theorem is
not used as a hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper Lifting.Generic
variable {R : Set ℕ}

theorem from_law {μ : ProbabilityMeasure (space R)} (h : (act R).ErgodicLaw μ) :
    ∃ A : Set ℤ, Independent A R ∧
      Tendsto (symmetric A) atTop (𝓝 ((μ : Measure _).real (event R))) := by
  obtain ⟨x,hx,hx'⟩ := two_sides h (read R)
  refine ⟨selected x,independent x,?_⟩
  have hu : ∫ y, read R y ∂(μ : Measure _) = (μ : Measure _).real (event R) := by
    change ∫ y, (event R).indicator (fun _ => (1:ℝ)) y ∂(μ : Measure _) = _
    rw [integral_indicator (clopen_event R).isOpen.measurableSet]
    simp
  rw [hu] at hx hx'
  exact (combine hx hx' (read R x)).congr' (Eventually.of_forall (fun n => (count x n).symm))

theorem near_half {ε : ℝ} (he : 0 < ε) :
    ∃ (R : Set ℕ) (A : Set ℤ) (d : ℝ), 0 ∉ R ∧ ChromaticRec R ∧
      Independent A R ∧ Tendsto (symmetric A) atTop (𝓝 d) ∧
      0 < d ∧ 1/2 - ε < d ∧ d ≤ 1/2 := by
  let δ := min ε (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hm,hr⟩ := chain hp
  obtain ⟨μ,h,hg⟩ := large_law hm
  obtain ⟨A,hi,ha⟩ := from_law h
  have hδ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc := recurrent hδ hr
  have hd : 0 < (μ : Measure _).real (event (distSet C)) := by linarith
  have hi' := hd.trans_le (from_symmetric ha)
  refine ⟨distSet C,A,_,fun h => (lt_irrefl _) h.1,hc,hi,ha,hd,?_,?_⟩
  · linarith [show δ ≤ ε from min_le_left _ _]
  · exact (from_symmetric ha).trans (consequences hc hi hi').2.2.2.2

end Katznelson.Correspondence.Kriz
end
