module
public import Revision.XPGIsometry
public import Katznelson.FamilyWord

/-! Proposition 6.2 in complex Euclidean coordinates, with the four assertions on one common word. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

theorem printed6_2 (B : Flag.Test) {P m : ℕ} (hp : 0 < P) (hm : 2 ≤ m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (N : ℕ) (S : Set ℕ) (z : ℤ → CS 2),
      0 < N ∧ P ∣ N ∧ S.Finite ∧ S.Nonempty ∧ Periodic z N ∧
      (∀ r ∈ S, P < r ∧ B.q * P ∣ r ∧ r < N) ∧
      (∀ x : B.K, ∃ r ∈ S, B.hit x (r/B.q)) ∧
      (∀ t h : ℤ, |(h:ℝ)| ≤ P → ‖c2 (z (t+h)) - c2 (z t)‖ < δ) ∧
      ∀ t : ℤ, ∀ r ∈ S, ‖c2 (z (t+r)) - ch 1 (root m) • c2 (z t)‖ < δ := by
  obtain ⟨D⟩ := Flag.periodic_word B hp hm hd
  refine ⟨D.N,D.S,asPair ∘ D.z,D.pos,D.divides,D.finite,D.nonempty,
    fun t => congrArg asPair (D.per t),D.legal,D.hits,?_,?_⟩
  · intro t h hh
    have he := dist_rot (D.z (t+h)) (D.z t) 0
    simp only [ch_zero,rot_zero,one_mul,one_smul] at he
    rw [comp_apply,comp_apply,he]
    exact D.slow t h hh
  · intro t r hr
    rw [comp_apply,comp_apply,dist_rot]
    exact D.act t r hr

end Katznelson.CentralShift
end
