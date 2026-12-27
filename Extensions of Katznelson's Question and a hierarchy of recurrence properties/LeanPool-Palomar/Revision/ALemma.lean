module
public import Revision.ABounds
public import Revision.APlanePower

/-! Lemma 21.2: a single finitely supported probability simultaneously approximates every specified invariant projection. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

theorem lemma21_2 {V : Times} (h : Windows V) {ι : Type} [Fintype ι]
    (P : ι → Plane) (hj : ∀ i, Joint (P i)) (x : ∀ i, (P i).H) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ α : Weight, α.On (V r) ∧
      ∀ i, dist (α.avg (fun n => (P i).U (b n) (x i))) ((P i).PB (x i)) < ε := by
  classical
  let Ok := fun (α : Weight) (i : ι) =>
    dist (α.avg (fun n => (P i).U (b n) (x i))) ((P i).PB (x i)) < ε
  suffices ∀ s : Finset ι, ∀ k, ∃ α : Weight, α.On (V k) ∧ ∀ i ∈ s, Ok α i by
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
    obtain ⟨β,hb,hi⟩ := (P i).one h (hj i) (x i) (k+1) he
    refine ⟨α.mix β,Weight.on_mix h ha hb,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact lt_of_le_of_lt ((P _).power.contract α β (x _)) hi
    unfold Ok
    rw [Weight.avg_swap]
    exact lt_of_le_of_lt ((P j).power.contract β α (x j)) (hs j hj)

end Katznelson.Lifting.Averaging
end
