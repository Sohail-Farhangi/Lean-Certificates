module
public import Revision.XGUpgrade

/-! Printed form of (19.6)–(19.8), with real lower bound and the sup norm on the j-torus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Spin Sphere CompactGrid MeasureTheory Tower

theorem printed19_2 (M : Flag.Test) {q : ℕ} (hq : 4 ≤ q) (B : ℝ) (j : ℕ)
    {τ : ℝ} (ht : 0 < τ) (L : Finset C(Spin,ℝ)) :
    ∃ (p : ℕ) (P : Spin → Spin) (D : Set ℕ), q < p ∧ Continuous P ∧ D.Finite ∧ D.Nonempty ∧
    (∀ d ∈ D, B < (d : ℝ) ∧ M.q ∣ d) ∧
    (∀ (u : M.K) (β : Fin j → UnitAddCircle), ∃ d ∈ D, M.hit u (d/M.q) ∧
      ‖d • β‖ < (1/2 : ℝ)^j) ∧
    (∀ d ∈ insert 1 D, ∀ z : Spin, dist (P (rot (d • root p)*z)) (rot (root q) * P z) < τ) ∧
    ∀ F ∈ L, ∀ z : Spin,
      |mean (fun i : Fin p => F (P (rot (grid i)*z))) - ∫ y, F y ∂law| < τ := by
  have he : 0 < (1/2 : ℝ)^j := by positivity
  obtain ⟨a⟩ := geometric19_2 M (by omega : 2 ≤ q) ⌈B⌉₊ j he ht L
  refine ⟨a.p,a.P,a.D,a.more,a.cont,a.finite,a.nonempty,?_,?_,a.action,a.average⟩
  · intro d hd
    obtain ⟨h,hq',_⟩ := a.legal d hd
    exact ⟨(Nat.le_ceil B).trans_lt (by exact_mod_cast h),hq'⟩
  intro u β
  obtain ⟨d,hd,h,h'⟩ := a.hits u β
  exact ⟨d,hd,h,(pi_norm_lt_iff he).mpr h'⟩


end Katznelson.Sampler
end
