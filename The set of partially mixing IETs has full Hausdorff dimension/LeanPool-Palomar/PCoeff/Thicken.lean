module

public import PCoeff.Box
public import PCoeff.ClosePairs

/-! # One-dimensional gain from independent rescaling -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {H U b : ℝ} {m : ℕ}

theorem thicken_bound (hd : 1 ≤ d) (S : Slice y H U) (hm : 0 < m)
    (hA : 0 ≤ A) (hb : 0 < b) (hh : 1 ≤ b*m) (hy : Face P y b A) :
    (P.prod (uniform hm)).Bound (thicken y time) b (spreadCost d H U * A) := by
  intro x r hr
  have hH := zero_lt_one.trans_le S.hn
  have h₁ := zero_lt_one.trans_le (widen_one S)
  have hr' := hb.trans_le hr
  let E := {i | ‖thicken y (@time m) i - x‖ ≤ r}
  rcases E.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · change (P.prod (uniform hm)).prob E ≤ _
    rw [h]
    simp only [Law.prob,Set.indicator_empty,Law.const]
    unfold spreadCost
    positivity
  have h' : b ≤ 2*H*r := hr.trans (le_mul_of_one_le_left hr'.le (by linarith [S.hn]))
  have hg := uniform_spread hm (hb.le.trans h')
    (hh.trans (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))) (time i.2)
  refine (thicken_event S (fun j : Fin m ↦ (time_mem j).1) x hi).trans ?_
  have hw := hy (y i.1) _ (hr.trans (le_mul_of_one_le_left hr'.le (widen_one S)))
  refine (mul_le_mul hw hg ((uniform hm).prob_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel hd]]
  unfold spreadCost
  ring

theorem thicken_all (hd : 1 ≤ d) (S : Slice y H U) (hm : 0 < m)
    (hA : 0 ≤ A) (N : ℕ) (hh : 1 ≤ rad N*m)
    (hy : ∀ n < N, Face P y (rad n) ((2:ℝ)^n*A)) (n : ℕ) (hn : n < N) :
    (P.prod (uniform hm)).Bound (thicken y time) (rad n)
      ((2:ℝ)^n*(spreadCost d H U * A)) := by
  rw [mul_left_comm]
  exact thicken_bound hd S hm (by positivity) (rad_pos n)
    (hh.trans (mul_le_mul_of_nonneg_right (rad_anti hn.le) (Nat.cast_nonneg m))) (hy n hn)

end Radial

end PMix.Fixed
