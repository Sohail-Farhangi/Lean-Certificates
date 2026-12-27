module
public import Revision.YQPair

/-! Transfer commutes with equivariant invertible actions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
variable {T : Ω → Ω} {R : Ω' → Ω'} (ht : MeasurePreserving T μ μ)
    (hr : MeasurePreserving R ν ν)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem intertwine (h : ∀ᵐ x ∂μ, f (T x) = R (f x)) (y : B ν) :
    B.pull ht (B.pull hf y) = B.pull hf (B.pull hr y) := by
  rw [B.pull_comp,B.pull_comp]
  apply B.ext
  refine (B.pull_ae _ _).trans (EventuallyEq.trans ?_ (B.pull_ae _ _).symm)
  exact h.mono fun _ he => congrArg y.rep he

theorem down_equivariant (h : ∀ᵐ x ∂μ, f (T x) = R (f x)) (hs : Surjective (B.pull hr))
    (x : B μ) : down hf (B.pull ht x) = B.pull hr (down hf x) := by
  apply unique
  intro z
  obtain ⟨y,rfl⟩ := hs z
  rw [pair,← intertwine hf ht hr h,← map_mul,B.pull_int,← map_mul,B.pull_int,pair]

theorem onto (Y : Process) (n : ℤ) : Surjective (B.pull (Y.mp n)) := by
  intro z
  exact ⟨B.pull (Y.mp (-n)) z,(B.pull_comp _ _ _).trans
    (B.pull_id _ (fun y => by rw [comp_apply,← Y.add,neg_add_cancel,Y.zero]) _)⟩

end Katznelson.Lifting.Fibres
end
