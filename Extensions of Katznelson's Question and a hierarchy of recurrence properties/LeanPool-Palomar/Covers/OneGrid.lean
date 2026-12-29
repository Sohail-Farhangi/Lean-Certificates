module
public import Covers.Daily
public import Katznelson.Spacer
public import Katznelson.Shifted

/-! One continuous phase curve works for a whole uniformly controlled family of tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

def Even (F : Refresh) (m : ℕ) (M δ ε : ℝ) :=
  ∀ f : Spin → ℝ, Continuous f → (∀ x, |f x| ≤ M) →
  (∀ x y, dist x y < δ → |f x - f y| ≤ ε/4) →
  ∀ (t : Torus) (u v : Spin), |avg (fun l : Fin m => f (u * F (t+l.val • root m))) -
    avg (fun l : Fin m => f (v * F (t+l.val • root m)))| ≤ ε

theorem even_grid {M δ ε : ℝ} (hm : 0 < M) (hd : 0 < δ) (he : 0 < ε) :
    ∃ F : Refresh, ∃ m : ℕ, 0 < m ∧ Even F m M δ ε := by
  obtain ⟨m,r,hn,hr,_,hg⟩ := Spacer.spacer hd (by positivity : 0 < ε/4/(2*M))
  refine ⟨⟨r,hr⟩,m,by omega,?_⟩
  intro f hf hb hu t u v
  have h (s : Spin) :
      |avg (fun l : Fin m => f (s * r (t+l.val • root m))) - ∫ y, f y ∂Spacer.law| ≤ ε/2 := by
    have ht := Tower.coupled_bound (by omega : 0 < m) (hg t)
      (fun l => f (s * r (t+l.val • root m))) (fun y => f (s*y))
      (hf.comp (continuous_const.mul continuous_id)) (fun _ => hb _) (fun _ => hb _)
      (by positivity : 0 ≤ ε/4) (fun _ _ hy => hu _ _ (by rw [FiniteRotation.spin_left]; exact hy))
    rw [integral_mul_left_eq_self,div_mul_cancel₀ _ (by positivity : 2*M ≠ 0)] at ht
    rw [avg_tower]
    exact ht.trans (by linarith)
  exact (abs_sub_le _ _ _).trans ((add_le_add (h u)
    ((abs_sub_comm _ _).le.trans (h v))).trans (by linarith))

end Katznelson.Eleven.Refreshing
end
