module
public import Covers.Film
public import Covers.SameLevel

/-! Forgetting the name and then the clock. Neither operation needs an onto hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

variable (C : B.Film)

def point (x : C.M) : Room D := x.val.1
def origin (x : C.M) : D.X := x.val.1.1
theorem point_cont : Continuous (B.point C) := continuous_subtype_val.fst
theorem origin_cont : Continuous (B.origin C) := (B.point_cont C).fst

def down (μ : ProbabilityMeasure C.M) := μ.map (B.origin C)
def middle (μ : ProbabilityMeasure C.M) := μ.map (B.point C)

theorem down_cont : Continuous (B.down C) := ProbabilityMeasure.continuous_map (B.origin_cont C)
variable {C} {μ : ProbabilityMeasure C.M}

theorem down_inv (h : C.move.InvariantLaw μ) : B.flow.InvariantLaw (B.down C μ) :=
  mapped (B.origin_cont C) (fun _ _ => rfl) h

theorem down_erg (h : C.move.ErgodicLaw μ) : B.flow.ErgodicLaw (B.down C μ) :=
  projected (B.origin_cont C) (fun _ _ => rfl) h

theorem middle_inv (h : C.move.InvariantLaw μ) : B.time.InvariantLaw (B.middle C μ) :=
  mapped (B.point_cont C) (fun _ _ => rfl) h

theorem zero_frontier (h : C.move.InvariantLaw μ) :
    (B.middle C μ : Measure (Room D)) (frontier B.U) = 0 := by
  rw [middle,ProbabilityMeasure.map_apply' _ (B.point_cont C).measurable.aemeasurable
    isClosed_frontier.measurableSet]
  have hh : ∀ᵐ x ∂(μ:Measure C.M), ∀ i,
      val B.C i (D.eye (B.origin C x)) ≠ B.threshold (B.origin C x) := by
    apply ae_all_iff.mpr
    intro i
    have ht := B.thin (B.down_inv h) i
    have hm : MeasurableSet {x | val B.C i (D.eye x) = B.threshold x} :=
      (isClosed_eq ((pass_cont B.C.toAtlas i).comp D.eye_cont) B.threshold_cont).measurableSet
    rw [down,ProbabilityMeasure.map_apply' _ (B.origin_cont C).measurable.aemeasurable hm] at ht
    rw [ae_iff]; simp only [ne_eq,not_not]; exact ht
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hh] with x hx hz
  rw [mem_preimage,B.window_open.frontier_eq] at hz
  have hc : closure B.U ⊆ {z | 0 ≤ B.gap z} :=
    closure_minimal (fun z he => (show 0 < B.gap z from he).le) (isClosed_le continuous_const B.gap_cont)
  have he : B.gap (B.point C x) = 0 := le_antisymm (not_lt.mp hz.2) (hc hz.1)
  exact hx _ (sub_eq_zero.mp he)

end Katznelson.Eleven.Tempo
end
