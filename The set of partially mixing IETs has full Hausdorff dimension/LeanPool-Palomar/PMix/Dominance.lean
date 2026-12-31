module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Basic

/-!
# A dominating power at the reciprocal embedding (§3)

Normalize by the last *participating* power, not necessarily the final
listed one. The remainder may vary arbitrarily with the observation index
provided that it is eventually bounded by C times the initial power.
-/

@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology

namespace PMix.Rounding

variable {l C : ℝ} {u w v : ℕ → ℕ} {x : ℕ → ℝ}

theorem gap_trans (h₁ : Tendsto (fun m => w m - u m) atTop atTop)
    (h₂ : Tendsto (fun m => v m - w m) atTop atTop) :
    Tendsto (fun m => v m - u m) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h₁.eventually_ge_atTop k, h₂.eventually_ge_atTop 1] with m hm hm'
  omega

theorem tendsto_div_pow_of_gap (hl : 1 < l)
    (hx : ∀ᶠ m in atTop, |x m| ≤ C * l ^ u m)
    (hgap : Tendsto (fun m => v m - u m) atTop atTop) :
    Tendsto (fun m => x m / l ^ v m) atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C / ε) hl
  filter_upwards [hx, hgap.eventually_ge_atTop (N+1)] with m hm hg
  change N+1 ≤ v m - u m at hg
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hp _),
    div_lt_iff₀ (pow_pos hp _)]
  have hc : C < ε * l ^ N := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN
  refine (hm.trans_lt (mul_lt_mul_of_pos_right hc (pow_pos hp _))).trans_le ?_
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le (by omega)) hε.le

section Family

variable {ι : Type*} [LinearOrder ι] [Fintype ι]
    {t : ι → ℕ → ℕ} {a : ι → ℝ}

/-- An arbitrary finite ordered family with pairwise divergent gaps.
Zero coefficients (even at the top of the list) are allowed. -/
theorem dominance_of_gaps (hl : 1 < l)
    (hx : ∀ᶠ m in atTop, |x m| ≤ C * l ^ u m)
    (ha : ∃ i, a i ≠ 0)
    (hu : ∀ i, Tendsto (fun m => t i m - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m => t j m - t i m) atTop atTop) :
    ∀ᶠ m in atTop, x m + ∑ i, a i * l ^ t i m ≠ 0 := by
  let S := univ.filter fun i => a i ≠ 0
  obtain ⟨i,hi⟩ := ha
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let z := S.max' hs
  have hz : a z ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  have hp := zero_lt_one.trans hl
  have htend (j : ι) : Tendsto (fun m => a j * l ^ t j m / l ^ t z m)
      atTop (𝓝 (if j = z then a z else 0)) := by
    by_cases hj : j = z
    · subst j
      simp only [ite_true, mul_div_cancel_right₀ _ (pow_pos hp _).ne']
      exact tendsto_const_nhds
    rw [ite_eq_right hj]
    by_cases hj' : a j = 0
    · simp [hj']
    have hjz : j < z := lt_of_le_of_ne
      (Finset.le_max' S j (mem_filter.mpr ⟨mem_univ _,hj'⟩)) hj
    exact tendsto_div_pow_of_gap (x := fun m => a j * l ^ t j m) (C := |a j|) hl
      (.of_forall fun m => by rw [abs_mul, abs_of_pos (pow_pos hp _)]) (ht j z hjz)
  have hsum := tendsto_finsetSum univ fun j _ => htend j
  have hlim : Tendsto (fun m => (x m + ∑ j, a j * l ^ t j m) / l ^ t z m)
      atTop (𝓝 (a z)) := by
    simpa only [div_eq_mul_inv, add_mul, sum_mul, sum_ite_eq', mem_univ, ite_true, zero_add]
      using (tendsto_div_pow_of_gap hl hx (hu z)).add hsum
  filter_upwards [hlim.eventually_ne hz] with m hm hzero
  exact hm (by rw [hzero, zero_div])

end Family

/-- It is enough to know divergence of successive gaps. This formulation
uses no `NeZero d` instance and therefore includes the empty family. -/
theorem successive_gaps {d : ℕ} {t : Fin d → ℕ → ℕ}
    (hfirst : ∀ i : Fin d, i.val = 0 → Tendsto (fun m => t i m - u m) atTop atTop)
    (hsucc : ∀ i j : Fin d, i.val + 1 = j.val → Tendsto (fun m => t j m - t i m) atTop atTop) :
    ∀ j, Tendsto (fun m => t j m - u m) atTop atTop ∧
      ∀ i, i < j → Tendsto (fun m => t j m - t i m) atTop atTop := by
  intro j
  induction j using Fin.strong_induction_on with
  | _ j ih =>
    by_cases hj : j.val = 0
    · exact ⟨hfirst j hj, fun i hi => by omega⟩
    let k : Fin d := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have he : k.val + 1 = j.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)
    obtain ⟨hu, ht⟩ := ih k (by omega)
    have hk := hsucc k j he
    refine ⟨gap_trans hu hk, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (show i ≤ k by omega) with h | h
    · exact gap_trans (ht i h) hk
    · exact h.symm ▸ hk

theorem dominance_of_successive_gaps {d : ℕ} {t : Fin d → ℕ → ℕ} {a : Fin d → ℝ}
    (hl : 1 < l)
    (hx : ∀ᶠ m in atTop, |x m| ≤ C * l ^ u m)
    (ha : ∃ i, a i ≠ 0)
    (hfirst : ∀ i : Fin d, i.val = 0 → Tendsto (fun m => t i m - u m) atTop atTop)
    (hsucc : ∀ i j : Fin d, i.val + 1 = j.val → Tendsto (fun m => t j m - t i m) atTop atTop) :
    ∀ᶠ m in atTop, x m + ∑ i, a i * l ^ t i m ≠ 0 := by
  have h := successive_gaps hfirst hsucc
  exact dominance_of_gaps hl hx ha (fun i => (h i).1) (fun i j => (h j).2 i)

end PMix.Rounding
