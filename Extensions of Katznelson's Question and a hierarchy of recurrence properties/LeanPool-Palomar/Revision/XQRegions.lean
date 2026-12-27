module
public import Revision.XQTargets

/-! Operations on open saturated neighborhoods of continuation classes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {W : Set X}

structure Region (T : System X) (A : Set X) : Prop where
  op : IsOpen A
  full : Whole T A

theorem Region.inter {U : Set X} (hu : Region T U) (hw : Region T W) : Region T (U ∩ W) :=
  ⟨hu.op.inter hw.op,fun x h y e => ⟨hu.full x h.1 y e,hw.full x h.2 y e⟩⟩

theorem Region.all {I : Type} (D : Finset I) (A : I → Set X)
    (h : ∀ i ∈ D, Region T (A i)) : Region T {x | ∀ i ∈ D, x ∈ A i} := by
  constructor
  · simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i hi => (h _ hi).op
  intro x hx y he i hi
  exact (h _ hi).full x (hx i hi) y he

variable [CompactSpace X] [Fact (Distal T)]

theorem agree_time {x y : X} (he : Agree T Set.univ x y) (n : ℤ) :
    Agree T Set.univ (T n x) (T n y) :=
  fun I _ u h h' => equal_tails u (step T n) (he I u h h')

theorem Region.pull (hw : Region T W) (n : ℤ) : Region T (T n ⁻¹' W) :=
  ⟨hw.op.preimage (T.cont n),fun _ h _ e => hw.full _ h _ (agree_time e n)⟩

theorem near_time {x : X} {V : Set X} (n : ℤ) (h : T n x ∈ nearSet T V) :
    x ∈ nearSet T (T n ⁻¹' V) := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨T (-n) y,?_,?_⟩
  · simpa only [Set.mem_preimage,← T.add,add_neg_cancel,T.zero] using hy
  simpa only [← T.add,neg_add_cancel,T.zero] using agree_time he (-n)


end Katznelson.Progression
end
