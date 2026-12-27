module
public import Revision.XSIndicator

/-! The open-set positivity input without invoking an external recurrence theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

namespace Positive
open Joining Hull Drive
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {T : System Y} {μ : ProbabilityMeasure Y}

/-- Positivity of the scalar ordinary limit used at the end of Section 21.5.
The test is the indicator of U, and the initial U is included in the intersection. -/
theorem ordinary_positive (he : T.ErgodicLaw μ) (ht : T.Minimal) (hd : Distal T)
    {U : Set Y} (ho : IsOpen U) (hn : U.Nonempty) {F : List Poly} (hf : JointRoot F) :
    let hU := positive_open ht he.1 ho hn
    ∃ (L : Space (measured he.1)) (c : ℝ), Ordinary ((product hU F).x) L ∧
      inner ℂ (oneEvent hU) L = (c : ℂ) ∧ 0 < c ∧
      Tendsto (fun m => (block m).avg
        (fun n => (measured he.1).μ.real (events (measured he.1) U F n))) atTop (𝓝 c) := by
  intro hU
  obtain ⟨J,hJ⟩ := realize (measured he.1)
  obtain ⟨L,hL⟩ := Walsh.interval_convergence (product hU F)
  have hh := near_of_hit (jointly_intersective hf) he ht hd J hJ U ho hn
  have hc := box_law hU hJ F
  refine ⟨L,_,hL,?_,ENNReal.toReal_pos hh.ne' (measure_ne_top _ _),hc⟩
  have hd' := (Complex.ofRealCLM.continuous.tendsto _).comp hc
  refine tendsto_nhds_unique (count_limit hU hL) (hd'.congr' (Eventually.of_forall fun m => ?_))
  simp only [comp_apply,Weight.avg,map_sum,map_smul]
  rfl
end Positive


end Katznelson.Lifting.Averaging
end
