module
public import Revision.TGridHit

/-! Countably many averages suffice for all continuous observables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open Sampler
variable {n : ℕ}

def tiny (l : ℕ) : ℝ := 1 / ((l:ℝ)+1)
theorem small (l : ℕ) : 0 < tiny l := by unfold tiny; positivity
theorem arbitrarily {ε : ℝ} (he : 0 < ε) : ∃ l, tiny l < ε := exists_nat_one_div_lt he

theorem all_tests (n : ℕ) :
    ∀ᶠ c in genericF n, ∀ F : C(X n,ℝ), ∀ ε : ℝ, 0 < ε → Balanced c F ε := by
  let H := denseSeq (C(X n,ℝ))
  have ha : ∀ᶠ c in genericF n, ∀ i l, Balanced c (H i) (tiny l) :=
    eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun l => grid_generic _ (small l)
  filter_upwards [ha] with c hc F ε he
  obtain ⟨i,hi⟩ := (denseRange_denseSeq (C(X n,ℝ))).exists_dist_lt F (half_pos he)
  obtain ⟨l,hl⟩ := arbitrarily (half_pos he)
  obtain ⟨j,m,hm,w,h⟩ := hc i l
  refine ⟨j,m,hm,w,fun x => ?_⟩
  have ht : |grid c.1 F j m x - grid c.1 (H i) j m x| ≤ ε/2 :=
    mean_close hm _ _ (fun _ => by
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist _).trans hi.le)
  exact (abs_sub_le _ (grid c.1 (H i) j m x) _).trans_lt (by linarith [h x])

end Katznelson.Stack
end
