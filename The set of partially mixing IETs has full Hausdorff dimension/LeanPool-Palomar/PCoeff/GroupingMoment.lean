module

public import PMix.WordMoment
public import PCoeff.GroupingDrift

/-! # A strict negative moment for the flag cocycle, uniform over flags -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Tree Filter
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k}

open PMix.NegativeMoment

theorem Wide.negative (h : Wide A δ) (P : Dictionary ι) :
    ∃ (m : ℕ) (θ q : ℝ), 0 < m ∧ 0 < θ ∧ 0 < q ∧ ∀ j (x : Flag k δ),
      P.iid.ev j m (fun w ↦ Real.exp (-θ * increment (multiply A w) x)) ≤ Real.exp (-q) := by
  obtain ⟨a,ha,hs⟩ := h.uniform P
  obtain ⟨m,hm,hn⟩ := (hs.and (eventually_gt_atTop 0)).exists
  obtain ⟨B,_,hb⟩ := increment_bound h.adm
  have hp := mul_pos (Nat.cast_pos.mpr hn) ha
  let θ := cutoff (m*a) (m*B)
  have ht : 0 < θ := cutoff_pos hp _
  have hf := factor_bounds hp ht (le_refl θ : θ ≤ cutoff (m*a) (m*B))
  have hf' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hf.1
  refine ⟨m,θ,-Real.log (NegativeMoment.factor (m*a) θ),hn,ht,
    neg_pos.mpr (Real.log_neg hf' hf.2),fun j x ↦ ?_⟩
  rw [neg_neg,Real.exp_log hf']
  exact P.iid.exp_bound _ (fun w hw ↦ (hb w x).trans_eq (by rw [hw])) (hm j x)
    ht.le (le_refl θ : θ ≤ cutoff (m*a) (m*B))

end PMix.Wedge
