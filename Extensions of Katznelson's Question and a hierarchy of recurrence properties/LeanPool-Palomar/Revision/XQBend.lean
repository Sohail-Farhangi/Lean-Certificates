module
public import Revision.XQTargets

/-! Translated polynomials, recentered at zero, and the uniform threshold avoiding collisions with original targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

def bend (p : Pol) (a : ℤ) := taylor a p - C (p.eval a)

theorem bend_eval (p : Pol) (a n : ℤ) :
    (bend p a).eval n = p.eval (a+n) - p.eval a := by
  rw [bend,eval_sub,taylor_eval,eval_C,add_comm n a]

theorem bend_zero (p : Pol) (a : ℤ) : (bend p a).eval 0 = 0 := by simp [bend_eval]
theorem bend_start {p : Pol} (h : p.eval 0 = 0) : bend p 0 = p := by simp [bend,h]
theorem bend_degree (p : Pol) (a : ℤ) : (bend p a).natDegree = p.natDegree := by
  rw [bend,natDegree_sub_C,natDegree_taylor]

theorem bend_top (p : Pol) (a : ℤ) (hp : 0 < p.natDegree) :
    (bend p a).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff,bend_degree,bend,coeff_sub,coeff_taylor_natDegree,
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; exact hp),sub_zero]

theorem beyond (F : Finset Pol) :
    ∃ m : ℤ, ∀ n ≥ m, ∀ p ∈ F, 1 < p.natDegree → ∀ q ∈ F, bend p n ≠ q := by
  apply eventually_atTop.mp
  apply (eventually_all_finset F).mpr
  intro p hp
  by_cases h : 1 < p.natDegree
  · have he : ∀ᶠ n : ℤ in atTop, ∀ q ∈ F, bend p n ≠ q := by
      apply (eventually_all_finset F).mpr
      intro q hq
      obtain ⟨k,hk⟩ := (Lifting.Averaging.Degree.collisions (q:=q) h).finite.bddAbove
      filter_upwards [eventually_gt_atTop k] with n hn h'
      apply hn.not_ge
      apply hk
      rw [Set.mem_ofPred_eq,←h',bend,sub_sub_cancel,natDegree_C]
    exact he.mono fun _ he _ => he
  exact Eventually.of_forall fun _ he => (h he).elim


end Katznelson.Progression
end
