module
public import Revision.YPlacement

/-! It suffices to have a positive limiting count for the given open set, law and polynomial family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive
variable {Z : Process} {A : Set Z.Y} {F : List Poly}
theorem send_positive {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) {P : Process → Prop}
    (hm : Placement P (returns C)) (hp : P Z) (h : Z.Pos A)
    (hi : ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n))) atTop (𝓝 c)) (L : ℕ) :
    ∃ t ∈ C.S, L < t ∧ Z.Pos (events Z A F (t:ℤ)) := by
  let w := product h (0::F)
  obtain ⟨g,hh,hw⟩ := hm (κ:=Unit) (Y:=fun _ => Z) (fun _ => hp) (fun _ => w)
  obtain ⟨c,hc,he⟩ := hi
  have hl : Tendsto (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n)))
      atTop (𝓝 (Signal.value Z (g ()))) := by
    refine ((Signal.value Z).continuous.tendsto _ |>.comp (hh ()).tendsto).congr'
      (Eventually.of_forall fun m => ?_)
    simp only [comp_apply,Weight.avg,map_sum,map_smul,w,measure]
  rw [tendsto_nhds_unique he hl] at hc
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
    ((Signal.value Z).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
  obtain ⟨α,ha,hb⟩ := hw 1 L δ hδ
  obtain ⟨i,hp⟩ := selected (F:=F) (α:=α) h (hu (Metric.mem_ball.mpr (hb ())))
  obtain ⟨v,hv,hv'⟩ := ha i
  obtain ⟨hS,hT⟩ := inside C hv
  refine ⟨_,hS,by omega,?_⟩
  change 1+v = α.t i at hv'
  rwa [Int.toNat_of_nonneg (by omega),hv']

end Katznelson.Lifting.Averaging.Positive
end
