module
public import Witness.Series
/-! An explicit summable tail, uniform for the previously selected
times. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def remainder (e : ℕ → ℝ) (j : ℕ) := ∑' i, e (i+(j+1))

theorem rem_limit {e : ℕ → ℝ} (he : Summable e) :
    Tendsto (remainder e) atTop (𝓝 0) := by
  have h : remainder e = fun j => (∑' i, e i) - ∑ i ∈ Finset.range (j+1), e i := by
    funext j
    exact eq_sub_of_add_eq' (he.sum_add_tsum_nat_add _)
  rw [h]
  simpa using (tendsto_const_nhds (x := ∑' i, e i)).sub
    (he.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))

theorem rem_le {e : ℕ → ℝ} (he : Summable e) (hp : ∀ i, 0 < e i) (j : ℕ) :
    remainder e j ≤ ∑' i, e i := by
  rw [← he.sum_add_tsum_nat_add (j+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (hp i).le)



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

theorem protect (he : Summable e) {j n : ℕ} (hn : 0 < n) (ht : n ≤ P j * (T j).len)
    (x : C1) :
    |D.phi x - ∑ i ∈ Finset.range (j+1), D.term i x| ≤ remainder e j / n := by
  have hs := D.summable he x
  change |(∑' i, D.term i x) - _| ≤ _
  rw [← hs.sum_add_tsum_nat_add (j+1),add_sub_cancel_left,← Real.norm_eq_abs]
  have hu (i : ℕ) : ‖D.term (i+(j+1)) x‖ ≤ e (i+(j+1)) / n := by
    let k := i+(j+1)
    have hn' : (n:ℝ) ≤ D.M k :=
      Nat.cast_le.mpr (ht.trans (D.protects j k (by unfold k; omega)))
    have hz : ‖(rep x:ℂ)‖ ≤ (k:ℝ)+1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,rep_norm]
      linarith [half_bound x,Nat.cast_nonneg (α := ℝ) k]
    have hh := (Complex.abs_re_le_norm _).trans_lt (D.small k _ hz)
    change |(D.complexTerm k (rep x)).re| < _ at hh
    rw [D.on_real,rep_wrap] at hh
    change ‖D.term k x‖ ≤ e k / n
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ D.M k + (1:ℝ)) (abs_nonneg _)).trans
      ((lt_div_iff₀ (by positivity)).mp hh).le
  have hv := ((summable_nat_add_iff (j+1)).mpr he).div_const (n:ℝ)
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff (j+1)).mpr hs).norm).trans ?_
  rw [remainder,← tsum_div_const]
  exact Summable.tsum_le_tsum hu ((summable_nat_add_iff (j+1)).mpr hs).norm hv
end Score
end Witness.Torus
