module
public import Revision.XPGIsometry
public import Katznelson.FamilyWord
public import Katznelson.TorusRotation

/-! Lemma 6.1 including the literal supremum over the entire torus. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

open FiniteRotation

theorem printed6_1 {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, d < N ∧ ∃ (f : (Fin N → Torus) → CS 2) (O : Set (Fin N → Torus)),
      Continuous f ∧ IsOpen O ∧
      (∀ w ∈ O, (⨆ x, ‖c2 (f (x+w)) - ch 1 (root m) • c2 (f x)‖) < δ) ∧
      ∀ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ d →
        ∃ u ∈ L, dropT u ∈ O := by
  obtain ⟨B⟩ := torus_rotations hm d hδ
  refine ⟨B.N,B.large,asPair ∘ B.f,B.O,asPair_cont.comp B.cont,B.op,?_,B.hit⟩
  intro w hw
  refine lt_of_le_of_lt (ciSup_le fun x => ?_) (half_lt_self hδ)
  rw [comp_apply,comp_apply,dist_rot]
  exact B.act w hw x

end Katznelson.CentralShift
end
