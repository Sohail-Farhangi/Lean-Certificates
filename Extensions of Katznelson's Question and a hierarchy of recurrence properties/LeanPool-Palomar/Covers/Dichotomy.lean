module
public import Covers.Conditional
public import Katznelson.Ergodic

/-! Ergodicity for the finite motions: the closed group of a conditional law contains the generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

theorem invariant_of_moves {ν : ProbabilityMeasure D.X}
    (h : ∀ g ∈ D.L.moves, MeasurePreserving g.home (ν:Measure D.X) ν) :
    B.flow.InvariantLaw ν := by
  apply (Paper.invariant_iff _ _).mpr
  exact closure_minimal (s:=D.L.moves) (fun g hg => h g hg) (closed_preserving ν) B.E.approx

theorem tail_event (he : B.flow.ErgodicLaw μ) {A : Set D.X} (ha : MeasurableSet A)
    (hi : ∀ g ∈ D.L.moves, g.home ⁻¹' A = A) :
    (μ:Measure D.X) A = 0 ∨ (μ:Measure D.X) Aᶜ = 0 := by
  refine or_iff_not_imp_left.mpr fun hp => ?_
  have hh : B.flow.InvariantLaw (restrictedLaw μ A hp) := by
    apply invariant_of_moves
    exact fun g hg => restrictedLaw_preserving hp ha (B.E.stable he.1 hg)
      (by rw [hi g hg])
  have heq : restrictedLaw μ A hp = μ := he.eq_of_ac hh ProbabilityTheory.cond_absolutelyContinuous
  rw [← heq]
  change (((μ:Measure D.X) A)⁻¹ • (μ:Measure D.X).restrict A) (Aᶜ) = 0
  rw [Measure.smul_apply,Measure.restrict_apply ha.compl,compl_inter_self,
    measure_empty,smul_zero]

end Katznelson.Eleven.Tempo
end
