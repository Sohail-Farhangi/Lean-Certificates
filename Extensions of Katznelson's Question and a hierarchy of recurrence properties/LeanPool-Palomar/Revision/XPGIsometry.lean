module
public import Revision.XPGPair
public import Revision.Lift

/-! Lemma 17.1 with the Euclidean metric of complex two-space and Lemma 11.3 in scalar coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

open scoped Quaternion
def c2 (u : CS 2) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u.val

theorem dist_rot (q v : Spin) (a : Torus) :
    ‖c2 (asPair q) - ch 1 a • c2 (asPair v)‖ = dist q (rot a * v) := by
  change _ = dist q.val (rot a * v).val
  have he : q.val - (rot a * v).val =
      joinQ (z q - ch 1 a * z v) (w q - ch 1 a * w v) := by
    rw [rot_join]
    rfl
  rw [dist_eq_norm,he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,joinQ_norm]
  rfl

theorem printed17_1 (θ : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ p : ℕ, ∃ _ : NeZero p, 2 ≤ p ∧ orderOf (pivot p) = p*(p+1) ∧
      (∀ g, pivot p * g = g * pivot p) ∧
      ∃ u : Twin p → CS 2, Continuous u ∧
        ∀ g, ‖c2 (u (pivot p*g)) - ch 1 (θ:Torus) • c2 (u g)‖ < η := by
  obtain ⟨p,hp,hp',_,hc,u,hu,ht⟩ := lemma17_1 θ he
  refine ⟨p,hp,hp',pivot_order _,hc,asPair ∘ u,asPair_cont.comp hu,fun g => ?_⟩
  rw [comp_apply,comp_apply,dist_rot]
  exact ht g

theorem printed11_3 {I : Type} (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (c : ∀ i, SU (q i)) (hc : ∀ g, c*g = g*c) {m : ℕ} (hm : 2 ≤ m) (he : c^m = 1) :
    ∃ f : CS 2 → (∀ i, SU (q i)), Continuous f ∧
      (∀ x, f (UnitVector.turn (root m) x) = c * f x) ∧ ∀ i, c i = 1 → ∀ x, f x i = 1 := by
  obtain ⟨f,hf,hc',hi⟩ := lemma11_3 q hq c hc hm he
  exact ⟨f ∘ asSpin,hf.comp asSpin_cont,fun x => by simp only [comp_apply,asSpin_rot,hc'],
    fun i hi' x => hi i hi' _⟩


end Katznelson.CentralShift
end
