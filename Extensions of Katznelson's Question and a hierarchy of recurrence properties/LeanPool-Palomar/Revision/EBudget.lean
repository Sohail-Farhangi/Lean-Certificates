module
public import Revision.EInitial
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Choice of the error budget and the modulus for every configuration of bounded size. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



theorem budget {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ m ≥ M, 0 < m ∧
      ∀ s ≤ n, 1 ≤ (m:ℝ) * (δ^s - (s:ℝ)*ε) := by
  let b := δ^n/2
  have hb : 0 < b := by unfold b; positivity
  let ε := b / ((n:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1/b)
  refine ⟨ε,he,M,fun m hm => ?_⟩
  have ht := hM.trans_le (Nat.cast_le.mpr hm)
  have hv : 0 < (m:ℝ) := lt_trans (by positivity) ht
  refine ⟨by exact_mod_cast hv,fun s hs => ?_⟩
  have h1 := pow_le_pow_of_le_one hd.le hl hs
  have h2 := mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ (n:ℝ)+1 from
    le_trans (Nat.cast_le.mpr hs) (le_add_of_nonneg_right zero_le_one)) he.le
  have h3 : ((n:ℝ)+1)*ε = b := mul_div_cancel₀ _ (by positivity)
  apply ((div_lt_iff₀ hb).mp ht).le.trans
  apply mul_le_mul_of_nonneg_left _ hv.le
  unfold b at h3 ⊢
  linarith

end Katznelson.TailBound
end
