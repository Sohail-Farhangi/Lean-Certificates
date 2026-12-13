module
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Function.Floor
public import Szemeredi.ArrayWitness

/-!
# A binary code with continuous bounded readout

The affine change of scale sends the entire closed interval into [0,1),
even at the upper endpoint and when the bound is zero. Clamping keeps the
bound valid on all bit strings, including at limit points of the codes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi.Seeds.RealBits

def scale (C x : ℝ) := (x + C) / (2 * (C + 1))

def encode (C x : ℝ) (i : ℕ) : Bool :=
  decide (Real.digits (scale C x) 2 i = 1)

def digit (a : Bool) : Fin 2 := if a then 1 else 0

def decode (C : ℝ) (u : ℕ → Bool) : ℝ :=
  max (-C) (min C (Real.ofDigits (digit ∘ u) * (2 * (C + 1)) - C))

theorem measurable_encode (C : ℝ) : Measurable (encode C) := by
  apply Measurable.of_eval
  intro i
  have hm : Measurable (scale C) :=
    (measurable_id.add_const C).div_const _
  exact (measurable_of_countable (fun n : ℕ => decide (Fin.ofNat 2 n = 1))).comp
    (hm.mul_const ((2 : ℕ) ^ (i + 1) : ℝ)).nat_floor

theorem continuous_decode (C : ℝ) : Continuous (decode C) := by
  have hd : Continuous (fun u : ℕ → Bool => digit ∘ u) :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := digit)).comp (continuous_apply i)
  exact continuous_const.max (continuous_const.min
    (((Real.continuous_ofDigits.comp hd).mul continuous_const).sub continuous_const))

theorem abs_decode_le {C : ℝ} (hc : 0 ≤ C) (u : ℕ → Bool) : |decode C u| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left _ _)⟩

theorem digit_encode (C x : ℝ) :
    digit ∘ encode C x = Real.digits (scale C x) 2 := by
  funext i
  simp only [Function.comp_apply, encode, digit, decide_eq_true_eq]
  split <;> omega

theorem decode_encode {C x : ℝ} (hx : |x| ≤ C) : decode C (encode C x) = x := by
  have h := abs_le.mp hx
  have hc := (abs_nonneg _).trans hx
  have hp : 0 < 2 * (C + 1) := by positivity
  have hscale : scale C x ∈ Ico 0 1 := by
    exact ⟨div_nonneg (by linarith [h.1]) hp.le, (div_lt_one hp).mpr (by linarith [h.2])⟩
  rw [decode, digit_encode, Real.ofDigits_digits (by decide) hscale,
    scale, div_mul_cancel₀ _ hp.ne', add_sub_cancel_right, min_eq_right h.2, max_eq_right h.1]

end Szemeredi.Seeds.RealBits
