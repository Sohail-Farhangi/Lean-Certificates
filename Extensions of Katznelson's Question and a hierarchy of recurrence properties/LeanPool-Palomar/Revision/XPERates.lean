module
public import Revision.Proposition29

/-! The finite-alphabet definition agrees with the usual vanishing Shannon entropy-rate limit for every partition. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound.Symbols
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Lifting MeasureTheory
open scoped ENNReal

theorem info_nonnegative (Z : Process) {E : Type} [Fintype E] (f : Z.Y → E) (m : ℕ) :
    0 ≤ info Z f m := by
  refine neg_nonneg.mpr (sum_nonpos (fun a _ => ?_))
  refine mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (Real.log_nonpos measureReal_nonneg ?_)
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem rate_zero_iff (Z : Process) : ZeroEntropy Z ↔
    ∀ {E : Type} [Fintype E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
      (f : Z.Y → E), Measurable f →
      Tendsto (fun m : ℕ => info Z f m / (m:ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h E _ _ _ _ f hf
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h f hf _ (half_pos he),eventually_gt_atTop 0] with m hm hp
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (info_nonnegative Z f m) (by positivity))]
    apply lt_of_le_of_lt _ (half_lt_self he)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm]
    exact hm
  intro h E _ _ _ _ f hf ε he
  filter_upwards [(h f hf).eventually (gt_mem_nhds he),eventually_gt_atTop 0] with m hm hp
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp hm).le.trans_eq (mul_comm _ _)


end Katznelson.TailBound.Symbols
end
