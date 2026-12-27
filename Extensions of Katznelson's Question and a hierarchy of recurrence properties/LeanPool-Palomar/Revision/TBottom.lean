module
public import Revision.TShift
public import Revision.TGauge

/-! Placing a uniformly hitting word in any neighborhood of a specified translation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open NilBohr.Alweiss
variable {n : ℕ}

theorem bottom_test (i : Fin n) (d : Token) {V U : Set (Motion (X n))}
    (hv : V ∈ 𝓝 (D n)) (hu : U ∈ 𝓝 (J i d)) (k L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (u : Base → Fiber n) (hc : Continuous u), tilt (gauge hc) (D n) ∈ V ∧
    ∃ S : Set ℕ, S.Finite ∧ HitsAt S k η ∧ ∀ s ∈ S, L < s ∧ tilt (gauge hc) ((D n)^s) ∈ U := by
  obtain ⟨α,ha,hV⟩ := trial hv
  obtain ⟨β,hb,hU⟩ := trial hu
  obtain ⟨W,hw,_⟩ := lifted i d
  obtain ⟨δ,hδ,h⟩ := multiple W.cont (lt_min ha hb)
  obtain ⟨j,hj,hb'⟩ := base_window hb L
  obtain ⟨A⟩ := Tower.word_exists (drum.pos j) W.order k hδ hη
  let u := drum.lift A.N (W.ψ ∘ A.z)
  have hc : Continuous u := drum.lift_cont _ _
  have hp : Periodic (W.ψ ∘ A.z) A.N := fun x => congrArg W.ψ (A.per x)
  refine ⟨u,hc,hV _ _ ?_,A.S,(Set.finite_Iio A.N).subset (fun _ hs =>
    (A.legal _ hs).2.2),A.hits,fun s hs => ⟨hj.trans_lt (A.legal _ hs).1,hU _ _ ?_⟩⟩
  · intro x
    simp only [gauge_apply,D,drift_apply,Prod.dist_eq,dist_self, max_lt_iff]
    refine ⟨ha,?_⟩
    have ht : |((1:ℤ):ℝ)| ≤ drum.T j := by
      simpa using (show (1:ℝ) ≤ drum.T j by exact_mod_cast drum.pos j)
    unfold u
    rw [read_word A.pos hp,Periods.lift]
    exact (h _ _ (A.slow _ _ ht) x.2).trans_le (min_le_left _ _)
  intro x
  simp only [D_pow,gauge_apply,drift_apply,J,L_apply,Prod.dist_eq,max_lt_iff]
  refine ⟨hb' _ _ (stay x.1 (A.legal _ hs).2.1),?_⟩
  unfold u
  rw [read_word A.pos hp,Periods.lift,← hw,← mul_assoc]
  simp only [Function.comp_apply,← W.step]
  exact (h _ _ (A.act _ s hs) x.2).trans_le (min_le_right _ _)

end Katznelson.Stack
end
