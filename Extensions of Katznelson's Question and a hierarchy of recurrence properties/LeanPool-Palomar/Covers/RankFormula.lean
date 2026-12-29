module
public import Covers.Rank

/-! Passing from pointwise strict inequalities to the uniform supremum in (14.1). -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

open ShortCover Lifting MeasureTheory Revised Paper

theorem equation14_1 (i : Fin n) (M : Margin) (W : Wave M) (g : Motion (X n)) :
    times i M W g = {t : ℕ | 0 < t ∧
      sSup (Set.range fun x => dist (obs i M W (g.home^[t] x))
        (R^5 * obs i M W x)) < M.δ} := by
  ext t
  refine and_congr_right fun _ => ?_
  simp only [to_pow]
  let f := fun x => dist (obs i M W ((g^t).home x)) (R^5 * obs i M W x)
  have hc : Continuous f := ((obs_cont i M W).comp (g^t).home.continuous).dist
    (continuous_const.mul (obs_cont i M W))
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α:=X n)) hc.continuousOn
  have he : sSup (Set.range f) = f u := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hu (Set.mem_univ x)
  change (∀ x, f x < M.δ) ↔ sSup (Set.range f) < M.δ
  rw [he]
  exact ⟨fun h => h u,fun h x => lt_of_le_of_lt (hu (Set.mem_univ x)) h⟩

end Katznelson.Stack.Clock
end
