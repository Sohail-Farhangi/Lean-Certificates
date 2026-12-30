module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Exact spectral parameters -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

def alpha (s : ℝ) := 1-2/s
def beta (s : ℝ) := (s-2)/(2*(s-1))

variable {s t : ℝ}

theorem alpha_pos (hs : 2 < s) : 0 < alpha s :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < s)).mpr hs)

theorem alpha_lt (hs : 2 < s) : alpha s < 1 :=
  sub_lt_self _ (div_pos (by norm_num) (by linarith))

theorem alpha_mono (ht : 2 < t) (h : t ≤ s) : alpha t ≤ alpha s := by
  unfold alpha
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by linarith) h) _

theorem beta_pos (hs : 2 < s) : 0 < beta s :=
  div_pos (sub_pos.mpr hs) (by linarith)

theorem beta_lt (hs : 2 < s) : beta s < 1/2 := by
  unfold beta
  have : 0 < s - 1 := by linarith
  field_simp
  linarith

theorem beta_form (hs : 2 < s) : beta s = alpha s / (1 + alpha s) := by
  have h := alpha_pos hs
  have h' : 0 < s-1 := by linarith
  have hp : 0 < s := by linarith
  rw [eq_div_iff (by positivity)]
  unfold beta alpha
  field_simp
  ring

theorem beta_compl (hs : 2 < s) : beta s / (1-beta s) = alpha s := by
  have h := alpha_pos hs
  rw [beta_form hs]
  field_simp
  ring

theorem alpha_exp (hs : 2 < s) : 2/(1-alpha s) = s := by
  have hp : 0 < s := by linarith
  unfold alpha
  field_simp
  ring

theorem beta_strict (ht : 2 < t) (h : t < s) : beta t < beta s := by
  have a : 0 < t-1 := by linarith
  have b : 0 < s-1 := by linarith
  unfold beta
  field_simp
  linarith

end Sharp
