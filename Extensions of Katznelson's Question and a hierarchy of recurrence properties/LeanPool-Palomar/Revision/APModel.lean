module
public import Revision.APCompare
public import Revision.APRun

/-! A Hilbert model for the shifts of a single test, and its projection estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Weight

structure Model (V : Times) where
  H : Type
  norm : NormedAddCommGroup H
  inner : InnerProductSpace ℝ H
  complete : CompleteSpace H
  U : Powers H
  g : H
  detects : U.Detects V

attribute [instance] Model.norm Model.inner Model.complete

namespace Model

variable {V : Times} (M : Model V)

def orbit (i : ℤ) := M.U.A i M.g
def err (α : Weight) := dist (α.avg M.orbit) (M.U.proj M.g)

theorem average (h : Windows V) {δ : ℝ} (hd : 0 < δ) (r : ℕ) :
    ∃ α : Weight, α.On (V r) ∧ M.err α < δ :=
  M.U.approximate h M.detects M.g r hd

theorem contract (α β : Weight) : M.err (α.mix β) ≤ M.err β :=
  M.U.contract α β M.g

theorem together (h : Windows V) {ι : Type} [Fintype ι] (m : ι → Model V)
    {δ : ℝ} (hd : 0 < δ) (r : ℕ) : ∃ α : Weight, α.On (V r) ∧ ∀ i, (m i).err α < δ := by
  classical
  suffices ∀ s : Finset ι, ∀ k, ∃ α : Weight, α.On (V k) ∧ ∀ i ∈ s, (m i).err α < δ by
    obtain ⟨α,ha,ht⟩ := this Finset.univ r
    exact ⟨α,ha,fun i => ht i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k
    obtain ⟨v,hv⟩ := h.inhabited k
    exact ⟨Weight.atTime v,fun _ => hv,by simp⟩
  | @insert i s _ ih =>
    intro k
    obtain ⟨α,ha,hs⟩ := ih (k+1)
    obtain ⟨β,hb,hi⟩ := (m i).average h hd (k+1)
    refine ⟨α.mix β,Weight.on_mix h ha hb,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact lt_of_le_of_lt ((m _).contract α β) hi
    unfold err
    rw [Weight.avg_swap]
    exact lt_of_le_of_lt ((m j).contract β α) (hs j hj)
end Model

end Katznelson.Lifting.Averaging
end
