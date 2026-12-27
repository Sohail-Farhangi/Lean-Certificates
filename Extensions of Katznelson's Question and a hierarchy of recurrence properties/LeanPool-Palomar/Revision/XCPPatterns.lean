module
public import Revision.XCPDictionary
public import Revision.Proposition29

/-! The finite-configuration correspondence recalled in §29.1; no cardinality or diameter bound is needed here. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction


open Lifting TailBound

def Patterns (F : Set (Finset ℤ)) : Prop :=
  ∀ A : Set ℤ, 0 < upperBanach A → ∃ I ∈ F, ∃ b : ℤ, ∀ i ∈ I, i+b ∈ A

theorem patterns_of_regular {F : Set (Finset ℤ)}
    (h : DensityRegular F (fun _ => True)) : Patterns F := by
  classical
  intro A ha
  obtain ⟨μ,he,hm⟩ := law A
  let T := shift A
  let Z : Process := ⟨Y A,inferInstance,μ,inferInstance,T,T.zero,T.add,he.1⟩
  have hp : 0 < (μ:Measure (Y A)) (one A) :=
    bot_lt_iff_ne_bot.mpr fun h => (ha.trans_le hm).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  obtain ⟨I,hi,hp'⟩ := h Z trivial _ ⟨(clopen A).isOpen.measurableSet,hp⟩
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp'.ne'
  let U := ⋂ i ∈ I, {y : Bits | y i = true}
  have ho : IsOpen U := isOpen_biInter_finset fun i _ =>
    (isOpen_discrete {true}).preimage (show Continuous (fun y : Bits => y i) from continuous_apply _)
  have hu : x.val ∈ U := by
    simp only [U,Set.mem_iInter,Set.mem_ofPred_eq]
    intro i hi'
    have a := hx i hi'
    change x.val (0+i) = true at a
    rwa [zero_add] at a
  obtain ⟨y,hy,⟨b,rfl⟩⟩ := mem_closure_iff.mp x.property U ho hu
  refine ⟨I,hi,b,fun i hi' => ?_⟩
  have hy' : word A (i+b) = true := Set.mem_iInter₂.mp hy i hi'
  exact of_decide_eq_true hy'

end Katznelson.Correspondence
end
