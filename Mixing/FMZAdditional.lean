module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mixing.FMZChacon
public import Mixing.FMZLimits

@[expose] public section

/-! ## Mixing.ChaconSafePrefixes -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Chacon trajectories inside a ternary prefix before crossing its boundary -/

section

open scoped Classical

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Unless the entire prefix consists of twos, the spacer bit is determined
before looking at the higher digits. -/
theorem chaconSpacerBit_scaleBranch (n r : ℕ) (hr : r+1 < 3^n) (x : ChaconOdometer) :
    chaconSpacerBit (chaconScaleBranch n r x) = chaconSpacerBit (r : ChaconOdometer) := by
  induction n generalizing r with
  | zero => simp only [pow_zero] at hr; omega
  | succ n ih =>
    let d := r%3
    let q := r/3
    have hrq : r = 3*q+d := (Nat.div_add_mod r 3).symm
    have h₀ : chaconScaleBranch (n+1) r x = 3 * chaconScaleBranch n q x + (d : ChaconOdometer) := by
      unfold chaconScaleBranch
      rw [pow_succ' (3 : ChaconOdometer)]
      nth_rw 1 [hrq]
      push_cast
      ring
    have h₁ : (r : ChaconOdometer) = 3*(q : ChaconOdometer)+(d : ChaconOdometer) := by exact_mod_cast hrq
    have hd : d < 3 := Nat.mod_lt r (by decide)
    rw [h₀, h₁]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with h | h | h
    · simp only [h, Nat.cast_zero, add_zero, chaconSpacerBit_three_mul]
    · simp only [h, Nat.cast_one, chaconSpacerBit_three_mul_add_one]
    · simp only [h, Nat.cast_ofNat, chaconSpacerBit_three_mul_add_two]
      apply ih
      rw [pow_succ' (3 : ℕ) n] at hr
      omega

theorem chaconSpacer_scaleBranch_iff (n r : ℕ) (hr : r+1 < 3^n) (x : ChaconOdometer) :
    chaconScaleBranch n r x ∈ chaconSpacer ↔ (r : ChaconOdometer) ∈ chaconSpacer := by
  have hb := chaconSpacerBit_scaleBranch n r hr x
  unfold chaconSpacerBit at hb
  split_ifs at hb <;> simp_all

private theorem chaconTower_step_scaleBranch (n r : ℕ) (hr : r+1 < 3^n) (b : Bool) :
    ∃ (s : ℕ) (c : Bool), r ≤ s ∧ s ≤ r+1 ∧ ∀ x : ChaconOdometer,
      chaconTowerSystem.act (Multiplicative.ofAdd 1) (chaconScaleBranch n r x, b) =
        (chaconScaleBranch n s x, c) := by
  have hAct (x : ChaconOdometer) :
      chaconTowerSystem.act (Multiplicative.ofAdd 1) (chaconScaleBranch n r x, b) =
        towerNext chaconOdometerStep chaconSpacer (chaconScaleBranch n r x, b) := by
    change ((twoLevelTowerEquiv chaconOdometerStep chaconSpacer chaconSpacer_measurable).toEquiv ^
        (1 : ℤ)) _ = _
    rw [zpow_one]
    rfl
  have he (x : ChaconOdometer) :
      chaconOdometerStep (chaconScaleBranch n r x) = chaconScaleBranch n (r+1) x := by
    change (3 : ChaconOdometer)^n*x+r+1 = 3^n*x+((r+1 : ℕ) : ChaconOdometer)
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  cases b
  · by_cases hx : (r : ChaconOdometer) ∈ chaconSpacer
    · refine ⟨r, true, le_rfl, Nat.le_succ r, fun x ↦ ?_⟩
      simp only [hAct, towerNext, Bool.false_eq_true, ite_false, chaconSpacer_scaleBranch_iff n r hr,
        hx, ite_true, towerTop]
    · refine ⟨r+1, false, Nat.le_succ r, le_rfl, fun x ↦ ?_⟩
      simp only [hAct, towerNext, Bool.false_eq_true, ite_false, chaconSpacer_scaleBranch_iff n r hr,
        hx, he, towerBottom]
  · by_cases hx : (r : ChaconOdometer) ∈ chaconSpacer
    · refine ⟨r+1, false, Nat.le_succ r, le_rfl, fun x ↦ ?_⟩
      simp only [hAct, towerNext, ite_true, chaconSpacer_scaleBranch_iff n r hr, hx, he, towerBottom]
    · refine ⟨r, true, le_rfl, Nat.le_succ r, fun x ↦ ?_⟩
      simp only [hAct, towerNext, ite_true, chaconSpacer_scaleBranch_iff n r hr, hx, ite_false]

/-- Forward trajectories of length `t` starting at the same safe prefix
have identical changing low prefixes and tower levels, for every high tail. -/
theorem chaconTower_act_safePrefix_forward (n r t : ℕ) (hr : r+t < 3^n) (b : Bool) :
    ∃ (s : ℕ) (c : Bool), r ≤ s ∧ s ≤ r+t ∧ ∀ x : ChaconOdometer,
      chaconTowerSystem.act (Multiplicative.ofAdd (t : ℤ)) (chaconScaleBranch n r x, b) =
        (chaconScaleBranch n s x, c) := by
  induction t with
  | zero =>
    refine ⟨r, b, le_rfl, Nat.le_add_right _ _, fun x ↦ ?_⟩
    change chaconTowerSystem.act 1 _ = _
    rw [chaconTowerSystem.act_one]
    rfl
  | succ t ih =>
    obtain ⟨s, c, hrs, hst, hAct⟩ := ih (by omega)
    obtain ⟨s', c', hss, hss', hAct'⟩ := chaconTower_step_scaleBranch n s (by omega) c
    refine ⟨s', c', by omega, by omega, fun x ↦ ?_⟩
    have hsum : Multiplicative.ofAdd ((↑(t+1) : ℤ)) =
        Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (t : ℤ) := by
      change (↑(t+1) : ℤ) = 1 + t
      push_cast
      omega
    rw [hsum, chaconTowerSystem.act_mul, Function.comp_apply, hAct, hAct']

private theorem chaconTower_stepBack_scaleBranch (n r : ℕ) (hr : r+1 < 3^n) (hr₀ : 0 < r)
    (b : Bool) :
    ∃ (s : ℕ) (c : Bool), s ≤ r ∧ r ≤ s+1 ∧ ∀ x : ChaconOdometer,
      chaconTowerSystem.act (Multiplicative.ofAdd (-1)) (chaconScaleBranch n r x, b) =
        (chaconScaleBranch n s x, c) := by
  have hAct (x : ChaconOdometer) :
      chaconTowerSystem.act (Multiplicative.ofAdd (-1)) (chaconScaleBranch n r x, b) =
        towerPrevious chaconOdometerStep chaconSpacer (chaconScaleBranch n r x, b) := by
    change ((twoLevelTowerEquiv chaconOdometerStep chaconSpacer chaconSpacer_measurable).toEquiv ^
        (- (1 : ℤ))) _ = _
    rw [zpow_neg, zpow_one]
    rfl
  have he (x : ChaconOdometer) :
      chaconOdometerStep.symm (chaconScaleBranch n r x) = chaconScaleBranch n (r-1) x := by
    change (3 : ChaconOdometer)^n*x+r + -1 = 3^n*x+((r-1 : ℕ) : ChaconOdometer)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  cases b
  · by_cases hx : ((r-1 : ℕ) : ChaconOdometer) ∈ chaconSpacer
    · refine ⟨r-1, true, by omega, by omega, fun x ↦ ?_⟩
      simp only [hAct, towerPrevious, Bool.false_eq_true, ite_false, he,
        chaconSpacer_scaleBranch_iff n (r-1) (by omega), hx, ite_true, towerTop]
    · refine ⟨r-1, false, by omega, by omega, fun x ↦ ?_⟩
      simp only [hAct, towerPrevious, Bool.false_eq_true, ite_false, he,
        chaconSpacer_scaleBranch_iff n (r-1) (by omega), hx, towerBottom]
  · by_cases hx : (r : ChaconOdometer) ∈ chaconSpacer
    · refine ⟨r, false, le_rfl, Nat.le_succ r, fun x ↦ ?_⟩
      simp only [hAct, towerPrevious, ite_true, chaconSpacer_scaleBranch_iff n r hr, hx, towerBottom]
    · refine ⟨r, true, le_rfl, Nat.le_succ r, fun x ↦ ?_⟩
      simp only [hAct, towerPrevious, ite_true, chaconSpacer_scaleBranch_iff n r hr, hx, ite_false]

/-- A backward trajectory also depends only on the low prefix and tower
level, provided the prefix stays clear of the boundary. -/
theorem chaconTower_act_safePrefix_backward (n r t : ℕ) (hr : r+1 < 3^n) (ht : t ≤ r) (b : Bool) :
    ∃ (s : ℕ) (c : Bool), s ≤ r ∧ r ≤ s+t ∧ ∀ x : ChaconOdometer,
      chaconTowerSystem.act (Multiplicative.ofAdd (-(t : ℤ))) (chaconScaleBranch n r x, b) =
        (chaconScaleBranch n s x, c) := by
  induction t with
  | zero =>
    refine ⟨r, b, le_rfl, Nat.le_add_right _ _, fun x ↦ ?_⟩
    change chaconTowerSystem.act 1 _ = _
    rw [chaconTowerSystem.act_one]
    rfl
  | succ t ih =>
    obtain ⟨s, c, hrs, hst, hAct⟩ := ih (by omega)
    obtain ⟨s', c', hss, hss', hAct'⟩ := chaconTower_stepBack_scaleBranch n s
      (by omega) (by omega) c
    refine ⟨s', c', by omega, by omega, fun x ↦ ?_⟩
    have hsum : Multiplicative.ofAdd (-(↑(t+1) : ℤ)) =
        Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (-(t : ℤ)) := by
      change -(↑(t+1) : ℤ) = -1 + -(t : ℤ)
      push_cast
      omega
    rw [hsum, chaconTowerSystem.act_mul, Function.comp_apply, hAct, hAct']

end Mixing
end

/-! ## Mixing.ChaconSafePrefixMeasure -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Haar mass of the exceptional prefixes for short movements of the tower -/

section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The discarded low-digit prefix as an ordinary natural number. -/
noncomputable def chaconPrefixIndex (n : ℕ) (x : ChaconOdometer) : ℕ :=
  (PadicInt.toZModPow (p := 3) n x).val

theorem measurable_chaconPrefixIndex (n : ℕ) : Measurable (chaconPrefixIndex n) := by
  refine measurable_to_countable' (f := chaconPrefixIndex n) fun r ↦ ?_
  have he : chaconPrefixIndex n ⁻¹' {r} = chaconPrefix n ⁻¹' {(r : ChaconOdometer)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, chaconPrefixIndex, chaconPrefix, Nat.cast_inj]
  rw [he]
  exact measurable_chaconPrefix n (measurableSet_singleton _)

theorem chaconPrefixIndex_scaleBranch (n : ℕ) (r : ZMod (3^n)) (x : ChaconOdometer) :
    chaconPrefixIndex n (chaconScaleBranch n r.val x) = r.val := by
  rw [chaconPrefixIndex, chaconScaleBranch_residue]

theorem chaconPrefixIndex_lt (n : ℕ) (x : ChaconOdometer) : chaconPrefixIndex n x < 3^n :=
  ZMod.val_lt _

/-- Each prefix cylinder has mass `3⁻ⁿ` if the residue is in range and zero
otherwise. In particular its mass is at most `3⁻ⁿ`. -/
theorem measureReal_chaconPrefixIndex_eq_le (n r : ℕ) :
    chaconOdometerMeasure.real {x | chaconPrefixIndex n x = r} ≤ (↑(3^n : ℕ) : ℝ)⁻¹ := by
  let A := {x | chaconPrefixIndex n x = r}
  have hA : MeasurableSet A := measurable_chaconPrefixIndex n (measurableSet_singleton r)
  have he := integral_chaconScaleBranch_decomposition n ((integrable_const (1 : ℝ)).indicator hA)
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at he
  have hf (s : ZMod (3^n)) (x : ChaconOdometer) :
      A.indicator (fun _ ↦ (1 : ℝ)) (chaconScaleBranch n s.val x) =
        if s.val = r then 1 else 0 := by
    simp only [A, Set.indicator, mem_ofPred_eq, chaconPrefixIndex_scaleBranch]
  simp only [hf, integral_const, probReal_univ, smul_eq_mul, one_mul] at he
  rw [he]
  refine mul_le_of_le_one_right (by positivity) ?_
  by_cases hr : r < 3^n
  · let s : ZMod (3^n) := r
    have hs : s.val = r := ZMod.val_natCast_of_lt hr
    have hi (x : ZMod (3^n)) : x.val = r ↔ x = s :=
      ⟨fun h ↦ ZMod.val_injective (3^n) (h.trans hs.symm), fun h ↦ h ▸ hs⟩
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
  · have hs (x : ZMod (3^n)) : x.val ≠ r := fun h ↦ hr (h ▸ ZMod.val_lt x)
    simp only [hs, ite_false, Finset.sum_const_zero, zero_le_one]

/-- Prefixes too close to a boundary for the safe-prefix estimate at distance `t`. -/
noncomputable def chaconUnsafePrefix (n t : ℕ) : Set ChaconOdometer :=
  {x | chaconPrefixIndex n x < t ∨ 3^n ≤ chaconPrefixIndex n x + t + 1}

theorem chaconUnsafePrefix_measurable (n t : ℕ) : MeasurableSet (chaconUnsafePrefix n t) := by
  change MeasurableSet (chaconPrefixIndex n ⁻¹' {r | r < t ∨ 3^n ≤ r + t + 1})
  exact (measurable_chaconPrefixIndex n) MeasurableSet.of_discrete

/-- At most `2*t+1` of the equally weighted prefix cylinders can be unsafe for
an orbit movement of length `t`. -/
theorem measureReal_chaconUnsafePrefix_le (n t : ℕ) :
    chaconOdometerMeasure.real (chaconUnsafePrefix n t) ≤
      ((2*t+1 : ℕ) : ℝ) * (↑(3^n : ℕ) : ℝ)⁻¹ := by
  let A (r : ℕ) : Set ChaconOdometer := {x | chaconPrefixIndex n x = r}
  let L := ⋃ r ∈ Finset.range t, A r
  let R := ⋃ r ∈ Finset.range (t+1), A (3^n - 1 - r)
  have hsub : chaconUnsafePrefix n t ⊆ L ∪ R := by
    intro x hx
    have hq := chaconPrefixIndex_lt n x
    rcases hx with hx | hx
    · exact Or.inl (mem_iUnion.mpr ⟨chaconPrefixIndex n x, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hx, rfl⟩⟩)
    · let d := 3^n - 1 - chaconPrefixIndex n x
      have hd : d < t+1 := by dsimp [d]; omega
      have he : chaconPrefixIndex n x = 3^n - 1 - d := by dsimp [d]; omega
      exact Or.inr (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨Finset.mem_range.mpr hd, he⟩⟩)
  calc
    _ ≤ chaconOdometerMeasure.real (L ∪ R) := measureReal_mono hsub
    _ ≤ chaconOdometerMeasure.real L + chaconOdometerMeasure.real R :=
      measureReal_union_le _ _
    _ ≤ (∑ _ ∈ Finset.range t, (↑(3^n : ℕ) : ℝ)⁻¹) +
        (∑ _ ∈ Finset.range (t+1), (↑(3^n : ℕ) : ℝ)⁻¹) := by
      refine add_le_add ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
        ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
      · exact measureReal_chaconPrefixIndex_eq_le n r
      · exact measureReal_chaconPrefixIndex_eq_le n (3^n - 1 - r)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]; ring

/-- The exceptional prefix mass goes to zero for moves of sub-height length. -/
theorem tendsto_measureReal_chaconUnsafePrefix (t : ℕ → ℕ)
    (ht : Tendsto (fun n ↦ (t n : ℝ) / chaconTowerHeight n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ chaconOdometerMeasure.real (chaconUnsafePrefix n (t n))) atTop (𝓝 0) := by
  have hq : Tendsto (fun n : ℕ ↦ (((3^n : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ ((3 : ℝ)⁻¹)) (by norm_num))
  apply squeeze_zero (fun _ ↦ MeasureTheory.measureReal_nonneg)
    (g := fun n ↦ 4 * ((t n : ℝ) / chaconTowerHeight n) + (((3^n : ℕ) : ℝ)⁻¹))
  · intro n
    refine (measureReal_chaconUnsafePrefix_le n (t n)).trans ?_
    have hn := chaconTowerHeight_twice_add_one n
    rw [pow_succ] at hn
    have hN : chaconTowerHeight n ≤ 2*(3^n) := by omega
    have hR : (chaconTowerHeight n : ℝ) ≤ 2*((3^n : ℕ) : ℝ) := by exact_mod_cast hN
    have hH : 0 < chaconTowerHeight n := by cases n <;> simp [chaconTowerHeight]
    have hb : (t n : ℝ) / ((3^n : ℕ) : ℝ) ≤ 2*((t n : ℝ) / chaconTowerHeight n) := by
      have hH' : 0 < (chaconTowerHeight n : ℝ) := by exact_mod_cast hH
      have hq' : 0 < ((3^n : ℕ) : ℝ) := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hq' hH']
      nlinarith only [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (t n))]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← div_eq_mul_inv]
    rw [add_div, mul_div_assoc, one_div]
    linarith only [hb]
  · simpa only [mul_zero, zero_add] using ((ht.const_mul (4 : ℝ)).add hq)

private theorem chaconPrefix_coarse_scaleBranch {N n s : ℕ} (hN : N ≤ n) (hs : s < 3^n)
    (x : ChaconOdometer) :
    chaconPrefix N (chaconScaleBranch n s x) = chaconPrefix N (chaconScaleBranch n s 0) := by
  have hval : ((s : ZMod (3^n))).val = s := ZMod.val_natCast_of_lt hs
  have h₁ := chaconScaleBranch_residue n (s : ZMod (3^n)) x
  have h₂ := chaconScaleBranch_residue n (s : ZMod (3^n)) 0
  rw [hval] at h₁ h₂
  unfold chaconPrefix
  rw [← PadicInt.cast_toZModPow N n hN, ← PadicInt.cast_toZModPow N n hN, h₁, h₂]

/-- A low-prefix test evaluated after an arbitrary signed short move is
insensitive to the high tail on each safe prefix. -/
theorem chaconTower_safePrefix_test {N n : ℕ} (hN : N ≤ n)
    {E : Type*} (f : ChaconOdometer × Bool → E)
    (hf : ∀ (x : ChaconOdometer) (b : Bool), f (x, b) = f (chaconPrefix N x, b))
    (j : ℤ) (x : ChaconOdometer) (hx : x ∉ chaconUnsafePrefix n j.natAbs) (b : Bool) :
    f (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, b)) =
      f (chaconTowerSystem.act (Multiplicative.ofAdd j) (chaconPrefix n x, b)) := by
  let r := chaconPrefixIndex n x
  have hr : ¬(r < j.natAbs ∨ 3^n ≤ r + j.natAbs + 1) := hx
  have hr₁ : j.natAbs ≤ r := by omega
  have hr₂ : r + j.natAbs + 1 < 3^n := by omega
  have h₁ : chaconScaleBranch n r (chaconTail n x) = x := chaconScaleBranch_tail n x
  have h₂ : chaconScaleBranch n r 0 = chaconPrefix n x := by
    simp only [chaconScaleBranch, mul_zero, zero_add]
    rfl
  have hs : ∃ (s : ℕ) (c : Bool), s < 3^n ∧ ∀ y : ChaconOdometer,
      chaconTowerSystem.act (Multiplicative.ofAdd j) (chaconScaleBranch n r y, b) =
        (chaconScaleBranch n s y, c) := by
    by_cases h : 0 ≤ j
    · have hj : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg h
      obtain ⟨s, c, _, hs, he⟩ := chaconTower_act_safePrefix_forward n r j.natAbs (by omega) b
      exact ⟨s, c, by omega, hj ▸ he⟩
    · have hj : -(j.natAbs : ℤ) = j := by omega
      obtain ⟨s, c, hs, _, he⟩ := chaconTower_act_safePrefix_backward n r j.natAbs (by omega) hr₁ b
      exact ⟨s, c, by omega, hj ▸ he⟩
  obtain ⟨s, c, hs, he⟩ := hs
  nth_rw 1 [← h₁]
  rw [he, ← h₂, he, hf (chaconScaleBranch n s (chaconTail n x)) c,
    hf (chaconScaleBranch n s 0) c, chaconPrefix_coarse_scaleBranch hN hs]

end Mixing
end

/-! ## Mixing.ChaconColumns -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





section
noncomputable section
namespace Mixing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The point on level `l` over the tail `x` at the `n`th tower scale. -/
def chaconColumnPoint (n : ℕ) (l : ℤ) (x : ChaconOdometer) :
    ChaconOdometer × Bool :=
  chaconTowerSystem.act (Multiplicative.ofAdd l) (chaconScaleBranch n 0 x, false)

theorem measurable_chaconColumnPoint (n : ℕ) (l : ℤ) :
    Measurable (chaconColumnPoint n l) :=
  (chaconTowerSystem.preserves _).measurable.comp
    ((measurable_chaconScaleBranch n 0).prodMk measurable_const)

theorem chaconColumnPoint_shift (n : ℕ) (l s : ℤ) (x : ChaconOdometer) :
    chaconTowerSystem.act (Multiplicative.ofAdd s) (chaconColumnPoint n l x) =
      chaconColumnPoint n (s + l) x := by
  unfold chaconColumnPoint
  exact (congrFun (chaconTowerSystem.act_mul (Multiplicative.ofAdd s)
    (Multiplicative.ofAdd l)) _).symm

/-- Main-column return times depend only on the finite residue. -/
theorem chaconReturnSum_column (n r : ℕ) (hr : r < 3 ^ n) (x : ChaconOdometer) :
    chaconReturnSum r (chaconScaleBranch n 0 x) = chaconReturnSum r 0 := by
  induction r with
  | zero => simp [chaconReturnSum]
  | succ r ih =>
    have h : chaconScaleBranch n 0 x + (r : ChaconOdometer) = chaconScaleBranch n r x := by
      simp [chaconScaleBranch]
    rw [chaconReturnSum_succ, chaconReturnSum_succ, ih (by omega), h, zero_add,
      chaconSpacer_scaleBranch_iff n r hr x]

theorem chaconReturnSum_zero_strictMono : StrictMono (fun r ↦ chaconReturnSum r 0) := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [chaconReturnSum_succ]
  split <;> omega

private theorem chaconSpacerBit_last_prefix (n : ℕ) (x : ChaconOdometer) :
    chaconSpacerBit (chaconScaleBranch n (3 ^ n - 1) x) = chaconSpacerBit x := by
  induction n with
  | zero => simp [chaconScaleBranch]
  | succ n ih =>
    have h : chaconScaleBranch (n+1) (3^(n+1)-1) x =
        3 * chaconScaleBranch n (3^n-1) x + 2 := by
      unfold chaconScaleBranch
      have hpos : 0 < (3 : ℕ)^n := by positivity
      have he : 3^(n+1)-1 = 3*(3^n-1)+2 := by rw [pow_succ]; omega
      rw [he, pow_succ']
      push_cast
      ring
    rw [h, chaconSpacerBit_three_mul_add_two, ih]

theorem chaconColumn_last_spacer (n : ℕ) (x : ChaconOdometer) :
    chaconScaleBranch n (3 ^ n - 1) x ∈ chaconSpacer ↔ x ∈ chaconSpacer := by
  have h := chaconSpacerBit_last_prefix n x
  unfold chaconSpacerBit at h
  split_ifs at h <;> simp_all

private theorem chaconZero_not_mem_spacer : (0 : ChaconOdometer) ∉ chaconSpacer := by
  have h := chaconSpacerBit_three_mul (0 : ChaconOdometer)
  simp only [mul_zero] at h
  intro h₀
  simp [chaconSpacerBit, h₀] at h

theorem chaconReturnSum_column_height (n : ℕ) :
    chaconReturnSum (3 ^ n) 0 = chaconTowerHeight n := by
  have h := chaconReturnSum_at_height n 1 0 (by positivity) (0 : ChaconOdometer)
  simpa [chaconSpacerCount, chaconSpacerBit, chaconZero_not_mem_spacer] using h

theorem chaconColumnPoint_returnSum (n r : ℕ) (hr : r < 3 ^ n) (x : ChaconOdometer) :
    chaconColumnPoint n (chaconReturnSum r 0 : ℤ) x = (chaconScaleBranch n r x, false) := by
  rw [← chaconReturnSum_column n r hr x]
  exact (chaconTower_return_action r (chaconScaleBranch n 0 x)).trans (by simp [chaconScaleBranch])

theorem chaconColumnPoint_spacer (n r : ℕ) (hr : r < 3 ^ n) (x : ChaconOdometer)
    (hx : chaconScaleBranch n r x ∈ chaconSpacer) :
    chaconColumnPoint n ((chaconReturnSum r 0 : ℤ) + 1) x =
      (chaconScaleBranch n r x, true) := by
  rw [add_comm, ← chaconColumnPoint_shift, chaconColumnPoint_returnSum n r hr,
    chaconTower_bottom_step, ite_eq_left hx]

theorem chaconColumnPoint_top (n : ℕ) (x : ChaconOdometer) (hx : x ∈ chaconSpacer) :
    chaconColumnPoint n (chaconTowerHeight n : ℤ) x =
      (chaconScaleBranch n (3 ^ n - 1) x, true) := by
  have hpos : 0 < (3 : ℕ)^n := by positivity
  have hr : 3 ^ n - 1 < (3 : ℕ) ^ n := by omega
  have hs : 3 ^ n - 1 + 1 = (3 : ℕ)^n := by omega
  have h0 : ((3 ^ n - 1 : ℕ) : ChaconOdometer) ∉ chaconSpacer := by
    simpa only [chaconScaleBranch, mul_zero, zero_add] using
      (chaconColumn_last_spacer n 0).not.mpr chaconZero_not_mem_spacer
  have he := chaconReturnSum_succ (3 ^ n - 1) (0 : ChaconOdometer)
  rw [hs, chaconReturnSum_column_height, zero_add, ite_eq_right h0] at he
  rw [he, Nat.cast_add, Nat.cast_one]
  exact chaconColumnPoint_spacer n _ hr x ((chaconColumn_last_spacer n x).mpr hx)

/-- A level below the height lies in a residue and layer independent of the tail. -/
theorem chaconColumnPoint_core (n l : ℕ) (hl : l < chaconTowerHeight n) :
    ∃ (r : ℕ) (b : Bool), r < 3 ^ n ∧ ∀ x : ChaconOdometer,
      chaconColumnPoint n (l : ℤ) x = (chaconScaleBranch n r x, b) := by
  have he : ∃ r, l < chaconReturnSum r 0 := ⟨3 ^ n, chaconReturnSum_column_height n ▸ hl⟩
  let k := Nat.find he
  have hk := Nat.find_spec he
  have hkle := Nat.find_min' he (show l < chaconReturnSum (3 ^ n) 0 by
    rw [chaconReturnSum_column_height]; exact hl)
  change l < chaconReturnSum k 0 at hk
  change k ≤ 3 ^ n at hkle
  cases h : k with
  | zero => simp [h, chaconReturnSum] at hk
  | succ r =>
    have hr : r < (3 : ℕ)^n := by omega
    have hrl : chaconReturnSum r 0 ≤ l :=
      Nat.le_of_not_gt (Nat.find_min he (show r < Nat.find he by change r < k; omega))
    rw [h, chaconReturnSum_succ, zero_add] at hk
    rcases eq_or_ne l (chaconReturnSum r 0) with rfl | hn
    · exact ⟨r, false, hr, chaconColumnPoint_returnSum n r hr⟩
    · have hs : (r : ChaconOdometer) ∈ chaconSpacer := by
        by_contra h'
        rw [ite_eq_right h'] at hk
        omega
      rw [ite_eq_left hs] at hk
      have hlt : r + 1 < (3 : ℕ)^n := by
        by_contra! h'
        have hr' : r = 3 ^ n - 1 := by omega
        exact chaconZero_not_mem_spacer ((chaconColumn_last_spacer n 0).mp
          (by simpa [chaconScaleBranch, hr'] using hs))
      have h' : l = chaconReturnSum r 0 + 1 := by omega
      subst l
      exact ⟨r, true, hr, fun x ↦ by
        push_cast
        exact chaconColumnPoint_spacer n r hr x ((chaconSpacer_scaleBranch_iff n r hlt x).mpr hs)⟩

/-- The return to the origin of the column after advancing by `m` tails. -/
theorem chaconColumnPoint_advance (n m : ℕ) (l q : ℤ) (x : ChaconOdometer) :
    chaconColumnPoint n ((m * chaconTowerHeight n : ℕ) + q + l) x =
      chaconColumnPoint n (q + l - (chaconSpacerCount m x : ℤ)) (x + m) := by
  have h := chaconTower_action_at_height n m 0 (by positivity) x
  change chaconColumnPoint n (m * chaconTowerHeight n : ℕ) x =
    chaconColumnPoint n (-(chaconSpacerCount m x : ℤ)) (x + m) at h
  rw [show (↑(m * chaconTowerHeight n) : ℤ) + q + l = q + l + ↑(m * chaconTowerHeight n) by ring,
    ← chaconColumnPoint_shift, h, chaconColumnPoint_shift, sub_eq_add_neg]

end Mixing
end
end

/-! ## Mixing.ChaconColumnMeasure -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section
namespace Mixing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Each main level receives this mass times the probability of its tail. -/
def chaconColumnWeight (n : ℕ) : ℝ :=
  ((1 + chaconOdometerMeasure chaconSpacer)⁻¹).toReal * (↑(3^n : ℕ) : ℝ)⁻¹

theorem chaconColumnWeight_nonneg (n : ℕ) : 0 ≤ chaconColumnWeight n := by
  unfold chaconColumnWeight
  positivity

theorem tendsto_chaconColumnWeight : Tendsto chaconColumnWeight atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ ((1 + chaconOdometerMeasure chaconSpacer)⁻¹).toReal *
    (↑(3^n : ℕ) : ℝ)⁻¹) atTop (𝓝 0)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul
      ((1 + chaconOdometerMeasure chaconSpacer)⁻¹).toReal

private theorem zmod_finEquiv_val (q : ℕ) [NeZero q] (r : Fin q) :
    (ZMod.finEquiv q r).val = r.val := by
  cases q with
  | zero => exact Fin.elim0 r
  | succ q => rfl

private theorem sum_zmod_eq_sum_range {E : Type*} [AddCommMonoid E]
    (q : ℕ) [NeZero q] (f : ℕ → E) :
    (∑ r : ZMod q, f r.val) = ∑ r ∈ Finset.range q, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Equiv.sum_comp (ZMod.finEquiv q).toEquiv (fun r : ZMod q ↦ f r.val)).symm.trans ?_
  exact Finset.sum_congr rfl fun r _ ↦ congrArg f (zmod_finEquiv_val q r)

private theorem chaconColumn_sum_returns {E : Type*} [AddCommMonoid E] (f : ℕ → E) (q : ℕ) :
    (∑ l ∈ Finset.range (chaconReturnSum q 0), f l) =
      ∑ r ∈ Finset.range q, (f (chaconReturnSum r 0) +
        if (r : ChaconOdometer) ∈ chaconSpacer then f (chaconReturnSum r 0 + 1) else 0) := by
  induction q with
  | zero => simp [chaconReturnSum]
  | succ q ih =>
    rw [chaconReturnSum_succ, zero_add, Finset.sum_range_succ _ q]
    by_cases h : (q : ChaconOdometer) ∈ chaconSpacer
    · rw [ite_eq_left h, ite_eq_left h,
        show chaconReturnSum q 0 + 2 = (chaconReturnSum q 0 + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ac_rfl
    · rw [ite_eq_right h, ite_eq_right h, add_zero, Finset.sum_range_succ, ih]

/-- The exact measure formula for the main tower levels and the possible
extra spacer at one level above the column. -/
theorem integral_chaconColumn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ChaconOdometer × Bool → E} (hF : Measurable F)
    {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (n : ℕ) :
    (∫ x, F x ∂chaconTowerSystem.measure) =
      chaconColumnWeight n • ((∑ l ∈ Finset.range (chaconTowerHeight n),
        ∫ x, F (chaconColumnPoint n (l : ℤ) x) ∂chaconOdometerMeasure) +
        ∫ x in chaconSpacer, F (chaconColumnPoint n (chaconTowerHeight n : ℤ) x)
          ∂chaconOdometerMeasure) := by
  let μ := chaconOdometerMeasure
  let g (x : ChaconOdometer) := F (x, false)
  let h (x : ChaconOdometer) := chaconSpacer.indicator (fun x ↦ F (x, true)) x
  let f (l : ℕ) := ∫ x, F (chaconColumnPoint n (l : ℤ) x) ∂μ
  let Q := (3 : ℕ)^n
  let top := ∫ x in chaconSpacer, F (chaconColumnPoint n (chaconTowerHeight n : ℤ) x) ∂μ
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (0, false))
  have hg : Integrable g μ := Integrable.of_bound
    (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ hB (x, false))
  have hh : Integrable h μ := (Integrable.of_bound
    (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ hB (x, true))).indicator chaconSpacer_measurable
  have hIntSp : (∫ x in chaconSpacer, F (x, true) ∂μ) = ∫ x, h x ∂μ :=
    (integral_indicator chaconSpacer_measurable).symm
  rw [integral_chaconTower_split hF hB]
  change ((1 + μ chaconSpacer)⁻¹).toReal •
    ((∫ x, g x ∂μ) + ∫ x in chaconSpacer, F (x, true) ∂μ) = _
  rw [hIntSp, integral_chaconScaleBranch_decomposition n hg,
    integral_chaconScaleBranch_decomposition n hh, ← smul_add, smul_smul]
  change chaconColumnWeight n • _ = chaconColumnWeight n • _
  congr 1
  rw [sum_zmod_eq_sum_range (3^n) (fun r ↦ ∫ x, g (chaconScaleBranch n r x) ∂μ),
    sum_zmod_eq_sum_range (3^n) (fun r ↦ ∫ x, h (chaconScaleBranch n r x) ∂μ),
    ← Finset.sum_add_distrib]
  change (∑ r ∈ Finset.range Q,
    ((∫ x, g (chaconScaleBranch n r x) ∂μ) +
     (∫ x, h (chaconScaleBranch n r x) ∂μ))) =
     (∑ l ∈ Finset.range (chaconTowerHeight n), f l) + top
  have hE : (∑ r ∈ Finset.range Q, if r = Q-1 then top else 0) = top := by
    simp only [Finset.sum_ite_eq', Finset.mem_range, show Q-1 < Q by omega, ite_true]
  rw [← chaconReturnSum_column_height n, chaconColumn_sum_returns, ← hE,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrl : r < 3 ^ n := Finset.mem_range.mp hr
  rw [show (∫ x, g (chaconScaleBranch n r x) ∂μ) = f (chaconReturnSum r 0) by
    simp only [f, g, chaconColumnPoint_returnSum n r hrl]]
  rw [add_assoc]
  congr 1
  by_cases hs : r + 1 < 3 ^ n
  · have hn : r ≠ Q-1 := by omega
    simp only [hn, ite_false, add_zero]
    by_cases hp : (r : ChaconOdometer) ∈ chaconSpacer
    · rw [ite_eq_left hp]
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      have hx := (chaconSpacer_scaleBranch_iff n r hs x).mpr hp
      simp only [h, indicator_of_mem hx]
      rw [Nat.cast_add, Nat.cast_one, chaconColumnPoint_spacer n r hrl x hx]
    · rw [ite_eq_right hp]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun x ↦ indicator_of_notMem
        (fun hx ↦ hp ((chaconSpacer_scaleBranch_iff n r hs x).mp hx)) _
  · have hr' : r = Q-1 := by omega
    have hp : (r : ChaconOdometer) ∉ chaconSpacer := by
      intro hsp
      have hbad := (chaconColumn_last_spacer n 0).mp
        (show chaconScaleBranch n (3^n-1) 0 ∈ chaconSpacer by simpa [chaconScaleBranch, hr', Q] using hsp)
      have hz := chaconSpacerBit_three_mul (0 : ChaconOdometer)
      simp [chaconSpacerBit, hbad] at hz
    rw [ite_eq_right hp, ite_eq_left hr', zero_add]
    change _ = ∫ x in chaconSpacer, F (chaconColumnPoint n (chaconTowerHeight n : ℤ) x) ∂μ
    rw [← integral_indicator chaconSpacer_measurable]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ chaconSpacer
    · rw [indicator_of_mem hx, chaconColumnPoint_top n x hx]
      have hhx := (chaconColumn_last_spacer n x).mpr hx
      change h (chaconScaleBranch n r x) = _
      rw [hr']
      exact indicator_of_mem hhx _
    · rw [indicator_of_notMem hx]
      exact indicator_of_notMem (fun he ↦ hx ((chaconColumn_last_spacer n x).mp (by
        simpa only [hr', Q] using he))) _

end Mixing
end
end

/-! ## Mixing.ChaconColumnCorrelations -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section
namespace Mixing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A test depends only on finitely many odometer digits and the layer. -/
def IsChaconPrefixTest (N : ℕ) (f : ChaconOdometer × Bool → ℂ) : Prop :=
  ∀ (x : ChaconOdometer) (b : Bool), f (x,b) = f (chaconPrefix N x,b)

theorem IsChaconPrefixTest.columnConstant {N n : ℕ} (hN : N ≤ n)
    {f : ChaconOdometer × Bool → ℂ} (hf : IsChaconPrefixTest N f)
    (l : ℕ) (hl : l < chaconTowerHeight n) (x : ChaconOdometer) :
    f (chaconColumnPoint n (l : ℤ) x) = f (chaconColumnPoint n (l : ℤ) 0) := by
  obtain ⟨r, b, hr, h⟩ := chaconColumnPoint_core n l hl
  have hval : ((r : ZMod (3^n))).val = r := ZMod.val_natCast_of_lt hr
  have h₁ := chaconScaleBranch_residue n (r : ZMod (3^n)) x
  have h₂ := chaconScaleBranch_residue n (r : ZMod (3^n)) 0
  rw [hval] at h₁ h₂
  rw [h x, h 0, hf (chaconScaleBranch n r x) b, hf (chaconScaleBranch n r 0) b]
  simp only [chaconPrefix, ← PadicInt.cast_toZModPow N n hN, h₁, h₂]

/-- The polynomial with the spacer probabilities, acting on pointwise
representatives. -/
def chaconHeightObservable (m : ℕ) (f : ChaconOdometer × Bool → ℂ)
    (x : ChaconOdometer × Bool) : ℂ :=
  ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
    f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ))) x)

theorem measurable_chaconHeightObservable (m : ℕ) {f : ChaconOdometer × Bool → ℂ}
    (hf : Measurable f) : Measurable (chaconHeightObservable m f) := by
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (hf.comp (chaconTowerSystem.preserves (Multiplicative.ofAdd (-(k : ℤ)))).measurable).const_smul
    (chaconSpacerProbability m k)

theorem norm_chaconHeightObservable_le (m : ℕ) {f : ChaconOdometer × Bool → ℂ}
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : ChaconOdometer × Bool) :
    ‖chaconHeightObservable m f x‖ ≤ (m+1 : ℝ) * C := by
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0, false))
  refine (norm_sum_le _ _).trans ?_
  have hs (k : ℕ) : ‖chaconSpacerProbability m k •
      f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ))) x)‖ ≤ C := by
    rw [chaconSpacerProbability, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC _)
    exact le_trans (MeasureTheory.measureReal_mono (Set.subset_univ _) (measure_ne_top _ _))
      (by simp)
  refine (Finset.sum_le_sum fun k _ ↦ hs k).trans_eq ?_
  simp

private theorem integral_chaconSpacerCount_select (m : ℕ) (a : ℕ → ℂ) :
    (∫ x, a (chaconSpacerCount m x) ∂chaconOdometerMeasure) =
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • a k := by
  let A (k : ℕ) : Set ChaconOdometer := {x | chaconSpacerCount m x = k}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    measurable_chaconSpacerCount m (measurableSet_singleton k)
  have h (x : ChaconOdometer) :
      a (chaconSpacerCount m x) = ∑ k ∈ Finset.range (m+1), (A k).indicator (fun _ ↦ a k) x := by
    simp only [A, indicator, mem_ofPred_eq, Finset.sum_ite_eq,
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (chaconSpacerCount_le m x)), ite_true]
  simp_rw [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hA k)]
    rfl
  · exact fun k _ ↦ (integrable_const (a k)).indicator (hA k)

/-- If the shifted level and all of its spacer corrections stay in the
main column, the high tail averages out exactly. -/
theorem integral_chaconColumn_shift_eq_heightObservable (n m l : ℕ) (r : ℤ)
    {N : ℕ} (hN : N ≤ n) {f g : ChaconOdometer × Bool → ℂ}
    (hf : IsChaconPrefixTest N f) (hg : IsChaconPrefixTest N g)
    (hl : l < chaconTowerHeight n) (hlo : (m : ℤ) ≤ r + l)
    (hhi : r + l < chaconTowerHeight n) :
    (∫ x, g (chaconColumnPoint n (l : ℤ) x) *
      f (chaconColumnPoint n ((m * chaconTowerHeight n : ℕ) + r + l) x)
      ∂chaconOdometerMeasure) =
    ∫ x, g (chaconColumnPoint n (l : ℤ) x) *
      chaconHeightObservable m f (chaconColumnPoint n (r+l) x)
      ∂chaconOdometerMeasure := by
  let a (k : ℕ) := g (chaconColumnPoint n (l : ℤ) 0) *
    f (chaconColumnPoint n (r+l-(k : ℤ)) 0)
  have hF (k : ℕ) (hk : k ≤ m) (x : ChaconOdometer) :
      f (chaconColumnPoint n (r+l-(k : ℤ)) x) =
        f (chaconColumnPoint n (r+l-(k : ℤ)) 0) := by
    have h₀ : 0 ≤ r+l-(k : ℤ) := by omega
    have he : ((r+l-(k : ℤ)).toNat : ℤ) = r+l-(k : ℤ) := Int.toNat_of_nonneg h₀
    have hh : (r+l-(k : ℤ)).toNat < chaconTowerHeight n := by omega
    rw [← he]
    exact hf.columnConstant hN _ hh x
  calc
    _ = ∫ x, a (chaconSpacerCount m x) ∂chaconOdometerMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      dsimp only
      rw [hg.columnConstant hN l hl x, chaconColumnPoint_advance,
        hF _ (chaconSpacerCount_le m x)]
    _ = ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • a k :=
      integral_chaconSpacerCount_select m a
    _ = _ := by
      symm
      calc
        _ = ∫ _ : ChaconOdometer, ∑ k ∈ Finset.range (m+1),
            chaconSpacerProbability m k • a k ∂chaconOdometerMeasure := by
          apply integral_congr_ae
          refine ae_of_all _ fun x ↦ ?_
          dsimp only
          rw [chaconHeightObservable, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [chaconColumnPoint_shift, show -(k : ℤ) + (r+l) = r+l-(k : ℤ) by ring,
            hg.columnConstant hN l hl x, hF k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
          exact (mul_smul_comm _ _ _)
        _ = _ := by simp [integral_const, measureReal_def]

end Mixing
end
end

/-! ## Mixing.ChaconPrefixDensity -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





section
noncomputable section
namespace Mixing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

theorem chaconPrefix_prefix {N n : ℕ} (hN : N ≤ n) (x : ChaconOdometer) :
    chaconPrefix N (chaconPrefix n x) = chaconPrefix N x := by
  have hz := congrArg (ZMod.cast : ZMod (3^n) → ZMod (3^N))
    (ZMod.natCast_zmod_val (PadicInt.toZModPow (p := 3) n x))
  rw [ZMod.cast_natCast (pow_dvd_pow 3 hN), PadicInt.cast_toZModPow N n hN] at hz
  unfold chaconPrefix
  rw [map_natCast, hz]

theorem IsChaconPrefixTest.mono {N n : ℕ} (hN : N ≤ n)
    {f : ChaconOdometer × Bool → ℂ} (hf : IsChaconPrefixTest N f) :
    IsChaconPrefixTest n f := by
  intro x b
  rw [hf x b, hf (chaconPrefix n x) b, chaconPrefix_prefix hN]

/-- A bounded observable depending on finitely many digits and the layer. -/
abbrev ChaconPrefixObservable :=
  {f : BoundedObservable (ChaconOdometer × Bool) // ∃ N, IsChaconPrefixTest N f}

private def chaconApproxObs (F : C(ChaconOdometer × Bool, ℂ)) (n : ℕ) :
    ChaconPrefixObservable :=
  ⟨{ toFun := fun x ↦ F (chaconPrefix n x.1, x.2)
     measurable := F.continuous.measurable.comp
       (((measurable_chaconPrefix n).comp measurable_fst).prodMk measurable_snd)
     bound := ‖F‖
     bound_nonneg := norm_nonneg _
     norm_le := fun _ ↦ F.norm_coe_le_norm _ },
   n, fun x b ↦ by
     change F (chaconPrefix n x,b) = F (chaconPrefix n (chaconPrefix n x),b)
     rw [chaconPrefix_prefix le_rfl]⟩

private theorem tendsto_chaconApproxObs (F : C(ChaconOdometer × Bool, ℂ)) :
    Tendsto (fun n ↦ (chaconApproxObs F n).val.l2 chaconTowerSystem.measure) atTop
      (𝓝 (ContinuousMap.toLp 2 chaconTowerSystem.measure ℂ F)) := by
  let μ := chaconTowerSystem.measure
  let L := ContinuousMap.toLp 2 μ ℂ F
  have hL := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSlice (b : Bool) : ∀ᶠ n in atTop, ∀ x : ChaconOdometer,
      ‖F (chaconPrefix n x,b) - F (x,b)‖ ≤ ε/2 := by
    have hcont : Continuous (fun x : ChaconOdometer ↦ F (x,b)) :=
      F.continuous.comp (continuous_id.prodMk continuous_const)
    have hu := CompactSpace.uniformContinuous_of_continuous hcont
    obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).eventually_lt_const hδ
    filter_upwards [hh] with n hn x
    exact (by simpa only [dist_eq_norm] using
      (hUniform (a := chaconPrefix n x) (b := x) ((dist_comm x (chaconPrefix n x)) ▸
        (dist_chaconPrefix_le n x).trans_lt hn)) :
          ‖F (chaconPrefix n x,b) - F (x,b)‖ < ε/2).le
  filter_upwards [hSlice false, hSlice true] with n hn₀ hn₁
  rw [dist_eq_norm]
  have he : ∀ᵐ x ∂μ, ‖((chaconApproxObs F n).val.l2 μ - L) x‖ ≤ ε/2 := by
    filter_upwards [Lp.coeFn_sub ((chaconApproxObs F n).val.l2 μ) L,
      (chaconApproxObs F n).val.coe_l2 μ, hL] with x hsub hf hval
    rw [hsub, Pi.sub_apply, hf, hval]
    rcases x with ⟨x,b⟩
    cases b
    · exact hn₀ x
    · exact hn₁ x
  have hnorm : ‖(chaconApproxObs F n).val.l2 μ - L‖ ≤ ε/2 := by
    simpa [measureUnivNNReal, measure_univ] using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε/2) he
  exact hnorm.trans_lt (by linarith)

/-- Bounded finite-prefix observables are dense in the tower's full L². -/
theorem denseRange_chaconPrefixObservable :
    DenseRange (fun f : ChaconPrefixObservable ↦ f.val.l2 chaconTowerSystem.measure) := by
  intro v
  let A := range (fun f : ChaconPrefixObservable ↦ f.val.l2 chaconTowerSystem.measure)
  have hD := ContinuousMap.toLp_denseRange (p := 2) ℂ chaconTowerSystem.measure ℂ ENNReal.ofNat_ne_top
  apply closure_minimal _ isClosed_closure (hD v)
  rintro x ⟨F, rfl⟩
  exact mem_closure_of_tendsto (tendsto_chaconApproxObs F)
    (Eventually.of_forall fun n ↦ show _ ∈ A from ⟨chaconApproxObs F n, rfl⟩)

/-- A finite-prefix test centered by subtracting its integral. -/
def chaconCenteredObservable (F : ChaconPrefixObservable) : BoundedObservable (ChaconOdometer × Bool) :=
  F.val.sub (BoundedObservable.const (∫ x, F.val x ∂chaconTowerSystem.measure))

theorem chaconCenteredObservable_prefix (F : ChaconPrefixObservable) :
    ∃ N, IsChaconPrefixTest N (chaconCenteredObservable F) := by
  obtain ⟨N, hN⟩ := F.property
  exact ⟨N, fun x b ↦ by
    simp only [chaconCenteredObservable, BoundedObservable.sub_apply, BoundedObservable.const_apply, hN x b]⟩

theorem ae_center_chaconPrefixObservable (F : ChaconPrefixObservable) :
    (center chaconTowerSystem.measure (F.val.l2 chaconTowerSystem.measure) :
      Lp ℂ 2 chaconTowerSystem.measure) =ᵐ[chaconTowerSystem.measure] chaconCenteredObservable F := by
  let μ := chaconTowerSystem.measure
  let f := F.val.l2 μ
  have hC : inner ℂ (constantOne μ) f = ∫ x, F.val x ∂μ := by
    rw [inner_constantOne_left]
    exact integral_congr_ae (F.val.coe_l2 μ)
  rw [show (center μ f : Lp ℂ 2 μ) = f - inner ℂ (constantOne μ) f • constantOne μ from rfl, hC]
  let c := ∫ x, F.val x ∂μ
  filter_upwards [F.val.coe_l2 μ, Lp.coeFn_sub f (c • constantOne μ),
    Lp.coeFn_smul c (constantOne μ), Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with x hx hsub hsmul hconst
  rw [hsub, Pi.sub_apply, hx, hsmul, Pi.smul_apply]
  change constantOne μ x = 1 at hconst
  rw [hconst, smul_eq_mul, mul_one]
  rfl

theorem denseRange_center_chaconPrefixObservable :
    DenseRange (fun f : ChaconPrefixObservable ↦
      center chaconTowerSystem.measure (f.val.l2 chaconTowerSystem.measure)) := by
  let μ := chaconTowerSystem.measure
  have hSurj : Function.Surjective (center μ) := by
    intro v
    refine ⟨v, Subtype.ext ?_⟩
    have hv : inner ℂ (constantOne μ) (v : Lp ℂ 2 μ) = 0 :=
      v.property (constantOne μ) (Submodule.mem_span_singleton_self _)
    change (v : Lp ℂ 2 μ) - inner ℂ (constantOne μ) (v : Lp ℂ 2 μ) • constantOne μ = v
    simp [hv]
  have hc : Continuous (center μ) := by
    apply Continuous.subtype_mk
    have hi : Continuous (fun x : Lp ℂ 2 μ ↦ ⟪constantOne μ, x⟫_ℂ) :=
      continuous_const.inner continuous_id
    exact continuous_id.sub (hi.smul (continuous_const : Continuous (fun _ : Lp ℂ 2 μ ↦ constantOne μ)))
  exact hSurj.denseRange.comp denseRange_chaconPrefixObservable hc

end Mixing
end
end

/-! ## Mixing.ChaconSubHeight -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section
namespace Mixing

open MeasureTheory Set
open scoped Classical ENNReal

/-- The shift of a nonnegative observable has the same integral as the
observable. Dropping main levels can only decrease that integral. -/
private theorem chaconColumn_partialNorm_le (n : ℕ) (I : Finset ℕ)
    (hI : I ⊆ Finset.range (chaconTowerHeight n))
    {F : ChaconOdometer × Bool → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (q : ℤ) :
    chaconColumnWeight n * (∑ l ∈ I, ∫ x, ‖F (chaconColumnPoint n (q+l) x)‖
      ∂chaconOdometerMeasure) ≤ ∫ x, ‖F x‖ ∂chaconTowerSystem.measure := by
  let S := chaconTowerSystem
  let v (x : ChaconOdometer × Bool) := ‖F x‖
  let w := v ∘ S.act (Multiplicative.ofAdd q)
  have hM : Measurable w := hF.norm.comp (S.preserves _).measurable
  have hC' (x : ChaconOdometer × Bool) : ‖w x‖ ≤ C := by
    change ‖‖F (S.act (Multiplicative.ofAdd q) x)‖‖ ≤ C
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC _
  have hShift : (∫ x, w x ∂S.measure) = ∫ x, v x ∂S.measure := by
    have he := integral_map (μ := S.measure)
      (S.preserves (Multiplicative.ofAdd q)).measurable.aemeasurable hF.norm.aestronglyMeasurable
    rw [(S.preserves _).map_eq] at he
    exact he.symm
  rw [← hShift, integral_chaconColumn hM hC' n]
  change chaconColumnWeight n * _ ≤ chaconColumnWeight n * _
  apply mul_le_mul_of_nonneg_left _ (chaconColumnWeight_nonneg n)
  simp_rw [← chaconColumnPoint_shift]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hI
    (fun _ _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))).trans ?_
  apply le_add_of_nonneg_right
  exact integral_nonneg (fun _ ↦ norm_nonneg _)

private theorem chaconColumn_correlation_norm_le (n l : ℕ) (q : ℤ)
    {f g : ChaconOdometer × Bool → ℂ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    ‖∫ x, g (chaconColumnPoint n (l : ℤ) x) * f (chaconColumnPoint n (q+l) x)
        ∂chaconOdometerMeasure‖ ≤
      D * ∫ x, ‖f (chaconColumnPoint n (q+l) x)‖ ∂chaconOdometerMeasure := by
  let F := f ∘ chaconColumnPoint n (q+l)
  let G := g ∘ chaconColumnPoint n l
  have hF : Integrable F chaconOdometerMeasure := Integrable.of_bound
    (hf.comp (measurable_chaconColumnPoint _ _)).aestronglyMeasurable C
    (ae_of_all _ fun _ ↦ hC _)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (0, false))
  have hFG : Integrable (fun x ↦ ‖G x * F x‖) chaconOdometerMeasure :=
    Integrable.of_bound ((hg.comp (measurable_chaconColumnPoint _ _)).mul
      (hf.comp (measurable_chaconColumnPoint _ _))).norm.aestronglyMeasurable (D*C)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
        exact mul_le_mul (hD _) (hC _) (norm_nonneg _) hD₀)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono hFG (hF.norm.const_mul _)
  intro x
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)

private theorem chaconColumn_badLevels_card (h m q : ℕ) :
    ((Finset.range h).filter fun l ↦
      ¬(m ≤ l+q ∧ l+q < h) ∧ ¬(h+m+1 ≤ l+q)).card ≤ 2*m+1 := by
  let I := (Finset.range h).filter fun l ↦ ¬(m ≤ l+q ∧ l+q < h) ∧ ¬(h+m+1 ≤ l+q)
  let J := Finset.range m ∪ Finset.Ico h (h+m+1)
  have he : I.card ≤ J.card := by
    refine Finset.card_le_card_of_injOn (fun l ↦ l+q) ?_ (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    intro l hl
    have hp := (Finset.mem_filter.mp hl).2
    apply Finset.mem_union.mpr
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  refine he.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range, Nat.card_Ico]
  omega

/-- At a time between two consecutive fixed height multiples, levels that
stay in the first column and levels that enter the next column contribute
the two adjacent height polynomials. The error comes from at most
`2*m+2` levels, including the optional extra spacer. -/
theorem norm_chaconTower_subHeight_correlation_le (n m q : ℕ) (hq : q < chaconTowerHeight n)
    {N : ℕ} (hN : N ≤ n) {f g : ChaconOdometer × Bool → ℂ}
    (hf₀ : IsChaconPrefixTest N f) (hg₀ : IsChaconPrefixTest N g)
    (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    ‖∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd
      ((m * chaconTowerHeight n + q : ℕ) : ℤ)) x) ∂chaconTowerSystem.measure‖ ≤
      D * ((∫ x, ‖chaconHeightObservable m f x‖ ∂chaconTowerSystem.measure) +
        ∫ x, ‖chaconHeightObservable (m+1) f x‖ ∂chaconTowerSystem.measure) +
      chaconColumnWeight n * (2*m+2 : ℝ) * (D*C) := by
  let S := chaconTowerSystem
  let h := chaconTowerHeight n
  let μ := chaconOdometerMeasure
  let w := chaconColumnWeight n
  let K := Finset.range h
  let I := K.filter fun l ↦ m ≤ l+q ∧ l+q < h
  let J := K.filter fun l ↦ h+m+1 ≤ l+q
  let B := K.filter fun l ↦ ¬(m ≤ l+q ∧ l+q < h) ∧ ¬(h+m+1 ≤ l+q)
  let t : ℤ := ((m*h+q : ℕ) : ℤ)
  let F (x : ChaconOdometer × Bool) := g x * f (S.act (Multiplicative.ofAdd t) x)
  let A (l : ℕ) := ∫ x, F (chaconColumnPoint n (l : ℤ) x) ∂μ
  let E := ∫ x in chaconSpacer, F (chaconColumnPoint n (h : ℤ) x) ∂μ
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (0, false))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0, false))
  have hFM : Measurable F := hg.mul (hf.comp (S.preserves _).measurable)
  have hFb (x : ChaconOdometer × Bool) : ‖F x‖ ≤ D*C := by
    change ‖g x * f (S.act (Multiplicative.ofAdd t) x)‖ ≤ D*C
    rw [norm_mul]
    exact mul_le_mul (hD _) (hC _) (norm_nonneg _) hD₀
  have hE : ‖E‖ ≤ D*C := by
    calc
      _ ≤ (D*C) * μ.real chaconSpacer :=
        norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (measure_ne_top _ _))
          (fun x _ ↦ hFb (chaconColumnPoint n (h : ℤ) x))
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hD₀ hC₀)
        ((measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp))
  have hB (l : ℕ) : ‖A l‖ ≤ D*C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := D*C)
      (ae_of_all _ fun x ↦ hFb (chaconColumnPoint n (l : ℤ) x))
  have hPart :
      (∑ l ∈ K, A l) = (∑ l ∈ I, A l) + (∑ l ∈ J, A l) + ∑ l ∈ B, A l := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hi : m ≤ l+q ∧ l+q < h
    · have hj : ¬h+m+1 ≤ l+q := by omega
      simp [hi, hj]
    · by_cases hj : h+m+1 ≤ l+q <;> simp [hi, hj]
  have hBranch (M : ℕ) (r : ℤ) (I' : Finset ℕ) (hI' : I' ⊆ K)
      (ht : t = ((M*h : ℕ) : ℤ) + r)
      (hl : ∀ l ∈ I', (M : ℤ) ≤ r+l ∧ r+l < h) :
      w * ‖∑ l ∈ I', A l‖ ≤ D * ∫ x, ‖chaconHeightObservable M f x‖ ∂S.measure := by
    let f' := chaconHeightObservable M f
    have hf' := measurable_chaconHeightObservable M hf
    have hC' := norm_chaconHeightObservable_le M hC
    have he (l : ℕ) (hm : l ∈ I') :
        A l = ∫ x, g (chaconColumnPoint n (l : ℤ) x) * f' (chaconColumnPoint n (r+l) x) ∂μ := by
      simp only [A, F, S, chaconColumnPoint_shift, ht]
      exact integral_chaconColumn_shift_eq_heightObservable n M l r hN hf₀ hg₀
        (Finset.mem_range.mp (hI' hm)) (hl l hm).1 (hl l hm).2
    have hL (l : ℕ) (hm : l ∈ I') : ‖A l‖ ≤
        D * ∫ x, ‖f' (chaconColumnPoint n (r+l) x)‖ ∂μ := by
      rw [he l hm]
      exact chaconColumn_correlation_norm_le n l r hf' hg hC' hD
    calc
      _ ≤ w * (∑ l ∈ I', D * ∫ x, ‖f' (chaconColumnPoint n (r+l) x)‖ ∂μ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hL))
          (chaconColumnWeight_nonneg n)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (chaconColumn_partialNorm_le n I' hI' hf' hC' r) hD₀
  have hI := hBranch m q I (Finset.filter_subset _ _) (by simp [t]) (by
    intro l hl
    have he := (Finset.mem_filter.mp hl).2
    rw [add_comm l q] at he
    exact_mod_cast he)
  have hJ := hBranch (m+1) ((q : ℤ)-h) J (Finset.filter_subset _ _) (by
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring) (by
    intro l hl
    have hlow := (Finset.mem_filter.mp hl).2
    have hup := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    omega)
  have hBad : w * (‖∑ l ∈ B, A l‖ + ‖E‖) ≤ w * (2*m+2 : ℝ) * (D*C) := by
    have hh : ‖∑ l ∈ B, A l‖ ≤ (B.card : ℝ) * (D*C) := by
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hB l).trans_eq (by simp))
    have hcard : (B.card : ℝ) ≤ 2*m+1 := by exact_mod_cast chaconColumn_badLevels_card h m q
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (chaconColumnWeight_nonneg n)
    calc
      _ ≤ (B.card : ℝ) * (D*C) + D*C := add_le_add hh hE
      _ ≤ (2*m+1 : ℝ) * (D*C) + D*C :=
        add_le_add (mul_le_mul_of_nonneg_right hcard (mul_nonneg hD₀ hC₀)) le_rfl
      _ = _ := by ring
  change ‖∫ x, F x ∂S.measure‖ ≤ _
  rw [integral_chaconColumn hFM hFb n]
  change ‖w • ((∑ l ∈ K, A l) + E)‖ ≤ _
  rw [hPart, norm_smul, Real.norm_of_nonneg (chaconColumnWeight_nonneg n)]
  calc
    _ ≤ w * (‖∑ l ∈ I, A l‖ + ‖∑ l ∈ J, A l‖ + (‖∑ l ∈ B, A l‖ + ‖E‖)) := by
      apply mul_le_mul_of_nonneg_left _ (chaconColumnWeight_nonneg n)
      have h₁ := norm_add_le (∑ l ∈ I, A l) (∑ l ∈ J, A l)
      have h₂ := norm_add_le ((∑ l ∈ I, A l) + (∑ l ∈ J, A l)) (∑ l ∈ B, A l)
      have h₃ := norm_add_le ((∑ l ∈ I, A l) + (∑ l ∈ J, A l) + (∑ l ∈ B, A l)) E
      linarith
    _ ≤ _ := by
      rw [mul_add w, mul_add w, mul_add D]
      exact add_le_add (add_le_add hI hJ) hBad

end Mixing
end
end

/-! ## Mixing.ChaconColumnOperators -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







section
noncomputable section
namespace Mixing

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology InnerProductSpace

local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

theorem ae_chaconHeightObservable_zero (m : ℕ)
    (v : meanZero chaconTowerSystem.measure) {f : ChaconOdometer × Bool → ℂ}
    (hv : (v : Lp ℂ 2 chaconTowerSystem.measure) =ᵐ[chaconTowerSystem.measure] f) :
    (chaconHeightPolynomialOperatorZero m v : Lp ℂ 2 chaconTowerSystem.measure)
      =ᵐ[chaconTowerSystem.measure] chaconHeightObservable m f := by
  let S := chaconTowerSystem
  let w (k : ℕ) : Lp ℂ 2 S.measure := S.koopmanRep (Multiplicative.ofAdd (-(k : ℤ))) v
  have he : (chaconHeightPolynomialOperatorZero m v : Lp ℂ 2 S.measure) =
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • w k := by
    let V := (meanZero S.measure).subtypeL
    change V (chaconHeightPolynomialOperatorZero m v) = _
    simp only [chaconHeightPolynomialOperatorZero, sum_apply, smul_apply, map_sum,
      ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [he]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (k : ℕ) : ↑↑(chaconSpacerProbability m k • w k) =ᵐ[S.measure]
      fun x ↦ chaconSpacerProbability m k • f (S.act (Multiplicative.ofAdd (-(k : ℤ))) x) := by
    let t := Multiplicative.ofAdd (-(k : ℤ))
    have hT := (Lp.coeFn_compMeasurePreserving (v : Lp ℂ 2 S.measure) (S.preserves t)).trans
      ((S.preserves t).quasiMeasurePreserving.ae_eq_comp hv)
    filter_upwards [Lp.coeFn_smul (chaconSpacerProbability m k) (w k), hT] with x hx hy
    change w k x = f (S.act t x) at hy
    rw [hx, Pi.smul_apply, hy]
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Finset.sum_apply, chaconHeightObservable]
  exact Finset.sum_congr rfl fun k _ ↦ hx k

theorem integral_norm_chaconHeightObservable_le (m : ℕ)
    (v : meanZero chaconTowerSystem.measure) {f : ChaconOdometer × Bool → ℂ}
    (hv : (v : Lp ℂ 2 chaconTowerSystem.measure) =ᵐ[chaconTowerSystem.measure] f) :
    (∫ x, ‖chaconHeightObservable m f x‖ ∂chaconTowerSystem.measure) ≤
      ‖chaconHeightPolynomialOperatorZero m v‖ := by
  let μ := chaconTowerSystem.measure
  let z := (chaconHeightPolynomialOperatorZero m v : Lp ℂ 2 μ)
  have he : (∫ x, ‖chaconHeightObservable m f x‖ ∂μ) = ∫ x, ‖z x‖ ∂μ :=
    integral_congr_ae ((ae_chaconHeightObservable_zero m v hv).symm.mono fun x hx ↦ congrArg norm hx)
  rw [he, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable z),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable z)]
  change _ ≤ ‖z‖
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp z).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

theorem chaconCentered_prefix_coeff (t : Multiplicative ℤ) (X Y : ChaconPrefixObservable) :
    ⟪center chaconTowerSystem.measure (X.val.l2 chaconTowerSystem.measure),
      chaconTowerSystem.koopmanZeroRep t
        (center chaconTowerSystem.measure (Y.val.l2 chaconTowerSystem.measure))⟫_ℂ =
      ∫ x, (chaconCenteredObservable X).conjugate x *
        chaconCenteredObservable Y (chaconTowerSystem.act t x) ∂chaconTowerSystem.measure := by
  let S := chaconTowerSystem
  let μ := S.measure
  let x := center μ (X.val.l2 μ)
  let y := center μ (Y.val.l2 μ)
  have hy := (Lp.coeFn_compMeasurePreserving (y : Lp ℂ 2 μ) (S.preserves t)).trans
    ((S.preserves t).quasiMeasurePreserving.ae_eq_comp (ae_center_chaconPrefixObservable Y))
  change ⟪(x : Lp ℂ 2 μ), S.koopmanRep t y⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_center_chaconPrefixObservable X, hy] with w hX hY
  change (x : Lp ℂ 2 μ) w = _ at hX
  change S.koopmanRep t y w = _ at hY
  rw [hX, hY, RCLike.inner_apply', BoundedObservable.conjugate_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- The two adjacent height polynomials control every centered cylinder
coefficient for a sub-height remainder. -/
theorem norm_chaconCentered_subHeight_coeff_le (X Y : ChaconPrefixObservable) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m q : ℕ, q < chaconTowerHeight n →
      ‖⟪center chaconTowerSystem.measure (X.val.l2 chaconTowerSystem.measure),
        chaconTowerSystem.koopmanZeroRep (Multiplicative.ofAdd
          ((m * chaconTowerHeight n + q : ℕ) : ℤ))
          (center chaconTowerSystem.measure (Y.val.l2 chaconTowerSystem.measure))⟫_ℂ‖ ≤
      (chaconCenteredObservable X).conjugate.bound *
        (‖chaconHeightPolynomialOperatorZero m
          (center chaconTowerSystem.measure (Y.val.l2 chaconTowerSystem.measure))‖ +
         ‖chaconHeightPolynomialOperatorZero (m+1)
          (center chaconTowerSystem.measure (Y.val.l2 chaconTowerSystem.measure))‖) +
        chaconColumnWeight n * (2*m+2 : ℝ) *
          ((chaconCenteredObservable X).conjugate.bound * (chaconCenteredObservable Y).bound) := by
  obtain ⟨K, hK⟩ := chaconCenteredObservable_prefix X
  obtain ⟨N, hN⟩ := chaconCenteredObservable_prefix Y
  let f := chaconCenteredObservable Y
  let g := (chaconCenteredObservable X).conjugate
  have hg : IsChaconPrefixTest K g := fun x b ↦
    congrArg (starRingEnd ℂ) (hK x b)
  refine ⟨max K N, fun n hn m q hq ↦ ?_⟩
  rw [chaconCentered_prefix_coeff]
  refine (norm_chaconTower_subHeight_correlation_le n m q hq hn
    (hN.mono (le_max_right _ _)) (hg.mono (le_max_left _ _))
    f.measurable g.measurable f.norm_le g.norm_le).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (integral_norm_chaconHeightObservable_le m _ (ae_center_chaconPrefixObservable Y))
    (integral_norm_chaconHeightObservable_le (m+1) _ (ae_center_chaconPrefixObservable Y)))
    g.bound_nonneg) le_rfl

set_option maxHeartbeats 1000000 in
/-- In the non-triadic branch of scale extraction, strong decay of the
adjacent column polynomials forces a zero limit on mean-zero L². -/
theorem chaconUltrafilter_zero_of_subHeight_decompositions
    {I : Type*} (p : Ultrafilter I) (t : I → ℕ) (m : ℕ → ℕ) (n q : ℕ → I → ℕ)
    (hn : ∀ r, Tendsto (n r) (p : Filter I) atTop)
    (hQ : ∀ r, ∀ᶠ j in (p : Filter I), q r j < chaconTowerHeight (n r j) ∧
      t j = m r * chaconTowerHeight (n r j) + q r j)
    (hDecay : ∀ v : meanZero chaconTowerSystem.measure,
      (Tendsto (fun r ↦ chaconHeightPolynomialOperatorZero (m r) v) atTop (𝓝 0)) ∧
      (Tendsto (fun r ↦ chaconHeightPolynomialOperatorZero (m r+1) v) atTop (𝓝 0))) :
    ultrafilterOperator chaconTowerSystem.koopmanZeroRep
      (p.map fun j ↦ Multiplicative.ofAdd (t j : ℤ)) = 0 := by
  let S := chaconTowerSystem
  let M := meanZero S.measure
  let U := S.koopmanZeroRep
  let f (j : I) := Multiplicative.ofAdd (t j : ℤ)
  let L := ultrafilterOperator U (p.map f)
  have hD (X Y : ChaconPrefixObservable) :
      ⟪center S.measure (X.val.l2 S.measure), L (center S.measure (Y.val.l2 S.measure))⟫_ℂ = 0 := by
    let x := center S.measure (X.val.l2 S.measure)
    let y := center S.measure (Y.val.l2 S.measure)
    let B := (chaconCenteredObservable X).conjugate.bound
    let C := (chaconCenteredObservable Y).bound
    obtain ⟨N, hN⟩ := norm_chaconCentered_subHeight_coeff_le X Y
    have hlim : Tendsto (fun j ↦ ‖⟪x, U (f j) y⟫_ℂ‖) (p : Filter I) (𝓝 ‖⟪x, L y⟫_ℂ‖) :=
      ((tendsto_ultrafilterOperator_coeff U (p.map f) x y).comp
        (show Tendsto f (p : Filter I) (p.map f : Filter _) from le_rfl)).norm
    have h (r : ℕ) : ‖⟪x, L y⟫_ℂ‖ ≤ B *
        (‖chaconHeightPolynomialOperatorZero (m r) y‖ + ‖chaconHeightPolynomialOperatorZero (m r+1) y‖) := by
      let z := B * (‖chaconHeightPolynomialOperatorZero (m r) y‖ +
        ‖chaconHeightPolynomialOperatorZero (m r+1) y‖)
      have hr := (((tendsto_chaconColumnWeight.comp (hn r)).mul_const (2*m r+2 : ℝ)).mul_const (B*C)).const_add z
      apply le_of_tendsto_of_tendsto hlim (by simpa only [zero_mul, add_zero] using hr)
      filter_upwards [hQ r, (hn r) (eventually_ge_atTop N)] with j hj hnj
      change ‖⟪x, U (f j) y⟫_ℂ‖ ≤ z + chaconColumnWeight (n r j) * (2*m r+2 : ℝ) * (B*C)
      have he : f j = Multiplicative.ofAdd ((m r * chaconTowerHeight (n r j) + q r j : ℕ) : ℤ) := by
        change Multiplicative.ofAdd (t j : ℤ) = _
        rw [hj.2]
      rw [he]
      exact hN (n r j) hnj (m r) (q r j) hj.1
    have hz : Tendsto (fun r ↦ B * (‖chaconHeightPolynomialOperatorZero (m r) y‖ +
        ‖chaconHeightPolynomialOperatorZero (m r+1) y‖)) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_add, mul_zero] using
        (((hDecay y).1.norm.add (hDecay y).2.norm).const_mul B)
    exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hz h) (norm_nonneg _))
  apply ContinuousLinearMap.ext
  intro y
  apply (ext_iff_inner_left ℂ).2
  intro x
  rw [zero_apply, inner_zero_right]
  exact denseRange_center_chaconPrefixObservable.induction_on₂
    (isClosed_eq (continuous_fst.inner (L.continuous.comp continuous_snd)) continuous_const) hD x y

end Mixing
end
end

/-! ## Mixing.ChaconDecayPolynomials -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Pointwise decay bounds for the Chacon height polynomials -/

section

open Polynomial Filter
open scoped Classical Topology

namespace Mixing

/-- The Chacon height polynomial at a complex spectral parameter. -/
noncomputable def chaconDecayValue (z : ℂ) (m : ℕ) : ℂ :=
  (chaconPolynomial m).eval₂ (algebraMap ℝ ℂ) z

/-- The larger of the norms of two consecutive height polynomials. -/
noncomputable def chaconDecayPair (z : ℂ) (m : ℕ) : ℝ :=
  max ‖chaconDecayValue z m‖ ‖chaconDecayValue z (m + 1)‖

/-- The one-digit contraction factor on the unit circle. -/
noncomputable def chaconDecayRatio (z : ℂ) : ℝ := (‖1 + z‖ + 1) / 3

theorem chaconDecayRatio_nonneg (z : ℂ) : 0 ≤ chaconDecayRatio z := by
  unfold chaconDecayRatio
  positivity

theorem chaconDecayRatio_le_one {z : ℂ} (hz : ‖z‖ = 1) : chaconDecayRatio z ≤ 1 := by
  have h := norm_add_le (1 : ℂ) z
  rw [norm_one, hz] at h
  unfold chaconDecayRatio
  linarith

theorem chaconDecayRatio_lt_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    chaconDecayRatio z < 1 := by
  have h := norm_add_le (1 : ℂ) z
  rw [norm_one, hz] at h
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    calc
      _ = Complex.normSq z := by rw [Complex.normSq_apply]; ring
      _ = ‖z‖ ^ 2 := Complex.sq_norm z |>.symm
      _ = 1 := by simp [hz]
  have hlt : z.re < 1 := by
    have hr := Complex.re_le_norm z
    rw [hz] at hr
    rcases hr.lt_or_eq with ht | he
    · exact ht
    · exfalso
      apply hne
      apply Complex.ext
      · simpa only [Complex.one_re] using he
      · rw [he] at hz'
        simpa only [Complex.one_im] using (sq_eq_zero_iff.mp (by nlinarith : z.im ^ 2 = 0))
  have hsq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    nlinarith
  unfold chaconDecayRatio
  have hn : ‖1 + z‖ < 2 := lt_of_le_of_ne (by linarith) (by
    intro he
    rw [he] at hsq
    linarith)
  linarith

theorem chaconDecayValue_zero (z : ℂ) : chaconDecayValue z 0 = 1 := by
  simp [chaconDecayValue, chaconPolynomial_zero]

theorem chaconDecayValue_one (z : ℂ) :
    chaconDecayValue z 1 = (2 : ℂ)⁻¹ * (1 + z) := by
  simp [chaconDecayValue, chaconPolynomial_one]

theorem chaconDecayValue_three (z : ℂ) (m : ℕ) :
    chaconDecayValue z (3*m) = z^m * chaconDecayValue z m := by
  simp [chaconDecayValue, chaconPolynomial_three, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem chaconDecayValue_three_add_one (z : ℂ) (m : ℕ) :
    chaconDecayValue z (3*m+1) =
      (3 : ℂ)⁻¹ * z^m * ((1 + z) * chaconDecayValue z m + chaconDecayValue z (m+1)) := by
  simp [chaconDecayValue, chaconPolynomial_three_add_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem chaconDecayValue_three_add_two (z : ℂ) (m : ℕ) :
    chaconDecayValue z (3*m+2) =
      (3 : ℂ)⁻¹ * z^m * (z * chaconDecayValue z m + (1 + z) * chaconDecayValue z (m+1)) := by
  simp [chaconDecayValue, chaconPolynomial_three_add_two, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem chaconDecayPair_nonneg (z : ℂ) (m : ℕ) : 0 ≤ chaconDecayPair z m :=
  (norm_nonneg _).trans (le_max_left ..)

theorem chaconDecayValue_norm_three {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖chaconDecayValue z (3*m)‖ = ‖chaconDecayValue z m‖ := by
  rw [chaconDecayValue_three, norm_mul, norm_pow, hz, one_pow, one_mul]

theorem chaconDecayValue_norm_three_add_one {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖chaconDecayValue z (3*m+1)‖ ≤ chaconDecayRatio z * chaconDecayPair z m := by
  rw [chaconDecayValue_three_add_one, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
  have h₁ := norm_add_le ((1 + z) * chaconDecayValue z m) (chaconDecayValue z (m+1))
  rw [norm_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (le_max_left ‖chaconDecayValue z m‖ ‖chaconDecayValue z (m+1)‖) (norm_nonneg (1 + z))
  have h₃ : ‖chaconDecayValue z (m+1)‖ ≤ chaconDecayPair z m := le_max_right ..
  rw [show ‖(3 : ℂ)⁻¹‖ = 1/3 by norm_num]
  unfold chaconDecayRatio chaconDecayPair at *
  nlinarith

theorem chaconDecayValue_norm_three_add_two {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖chaconDecayValue z (3*m+2)‖ ≤ chaconDecayRatio z * chaconDecayPair z m := by
  rw [chaconDecayValue_three_add_two, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
  have h₁ := norm_add_le (z * chaconDecayValue z m) ((1 + z) * chaconDecayValue z (m+1))
  rw [norm_mul, norm_mul, hz, one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (le_max_right ‖chaconDecayValue z m‖ ‖chaconDecayValue z (m+1)‖) (norm_nonneg (1 + z))
  have h₃ : ‖chaconDecayValue z m‖ ≤ chaconDecayPair z m := le_max_left ..
  rw [show ‖(3 : ℂ)⁻¹‖ = 1/3 by norm_num]
  unfold chaconDecayRatio chaconDecayPair at *
  nlinarith

theorem chaconDecayPair_append_one {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    chaconDecayPair z (3*m+1) ≤ chaconDecayRatio z * chaconDecayPair z m :=
  max_le (chaconDecayValue_norm_three_add_one hz m) (chaconDecayValue_norm_three_add_two hz m)

theorem chaconDecayPair_append_le {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) (d : Fin 3) :
    chaconDecayPair z (3*m + d.val) ≤ chaconDecayPair z m := by
  have he : chaconDecayRatio z * chaconDecayPair z m ≤ chaconDecayPair z m :=
    mul_le_of_le_one_left (chaconDecayPair_nonneg z m) (chaconDecayRatio_le_one hz)
  fin_cases d
  · change chaconDecayPair z (3*m+0) ≤ _
    rw [add_zero, chaconDecayPair, chaconDecayValue_norm_three hz]
    exact max_le (le_max_left ..) ((chaconDecayValue_norm_three_add_one hz m).trans he)
  · exact (chaconDecayPair_append_one hz m).trans he
  · change max ‖chaconDecayValue z (3*m+2)‖ ‖chaconDecayValue z (3*m+2+1)‖ ≤ _
    rw [show 3*m+2+1 = 3*(m+1) by omega, chaconDecayValue_norm_three hz]
    exact max_le ((chaconDecayValue_norm_three_add_two hz m).trans he) (le_max_right ..)

/-- A switch from ternary digit 0 to digit 2 contracts the consecutive pair. -/
theorem chaconDecayPair_append_zero_two {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    chaconDecayPair z (3*(3*m)+2) ≤ chaconDecayRatio z * chaconDecayPair z m := by
  refine max_le ?_ ?_
  · exact (chaconDecayValue_norm_three_add_two hz (3*m)).trans
      (mul_le_mul_of_nonneg_left (chaconDecayPair_append_le hz m 0) (chaconDecayRatio_nonneg z))
  · change ‖chaconDecayValue z (3*(3*m)+2+1)‖ ≤ _
    rw [show 3*(3*m)+2+1 = 3*(3*m+1) by omega, chaconDecayValue_norm_three hz]
    exact chaconDecayValue_norm_three_add_one hz m

/-- A switch from ternary digit 2 to digit 0 contracts the consecutive pair. -/
theorem chaconDecayPair_append_two_zero {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    chaconDecayPair z (3*(3*m+2)) ≤ chaconDecayRatio z * chaconDecayPair z m := by
  refine max_le ?_ ?_
  · rw [chaconDecayValue_norm_three hz]
    exact chaconDecayValue_norm_three_add_two hz m
  · exact (chaconDecayValue_norm_three_add_one hz (3*m+2)).trans
      (mul_le_mul_of_nonneg_left (chaconDecayPair_append_le hz m 2) (chaconDecayRatio_nonneg z))

theorem chaconDecayPair_le_one {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) : chaconDecayPair z m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [chaconDecayPair, zero_add, chaconDecayValue_zero, norm_one, chaconDecayValue_one,
        norm_mul, show ‖(2 : ℂ)⁻¹‖ = 1/2 by norm_num]
      have ht := norm_add_le (1 : ℂ) z
      rw [norm_one, hz] at ht
      exact max_le le_rfl (by linarith)
    · have hd : m / 3 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      let d : Fin 3 := ⟨m % 3, Nat.mod_lt _ (by decide)⟩
      have hEq : 3*(m/3) + d.val = m := by
        dsimp [d]
        omega
      rw [← hEq]
      exact (chaconDecayPair_append_le hz (m/3) d).trans (ih (m/3) hd)

/-- A uniform spectral bound for every positive-height polynomial. -/
theorem chaconDecayValue_norm_le_ratio {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) (hm : 0 < m) :
    ‖chaconDecayValue z m‖ ≤ chaconDecayRatio z := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let k := m / 3
    have hEq : m = 3*k + m % 3 := by dsimp [k]; omega
    have hk : k < m := Nat.div_lt_self hm (by decide)
    have hn : chaconDecayRatio z * chaconDecayPair z k ≤ chaconDecayRatio z :=
      mul_le_of_le_one_right (chaconDecayRatio_nonneg z) (chaconDecayPair_le_one hz k)
    have hd : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hd with hd | hd | hd
    · have he : m = 3*k := by omega
      rw [he, chaconDecayValue_norm_three hz]
      exact ih k hk (by omega)
    · have he : m = 3*k+1 := by omega
      rw [he]
      exact (chaconDecayValue_norm_three_add_one hz k).trans hn
    · have he : m = 3*k+2 := by omega
      rw [he]
      exact (chaconDecayValue_norm_three_add_two hz k).trans hn

end Mixing
end

/-! ## Mixing.ChaconDecayDigits -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Decay along the successive prefixes of an infinite ternary expansion -/

section

open Filter Set
open scoped Classical Topology

namespace Mixing

private theorem exists_chacon_contraction_digits (d : ℕ → Fin 3)
    (hNoZeroTail : ¬ ∃ N, ∀ n ≥ N, d n = 0)
    (hNoTwoTail : ¬ ∃ N, ∀ n ≥ N, d n = 2) (N : ℕ) :
    ∃ n ≥ N, d n = 1 ∨ (d n = 0 ∧ d (n + 1) = 2) ∨ (d n = 2 ∧ d (n + 1) = 0) := by
  by_contra! h
  have hstep (n : ℕ) (hn : N ≤ n) : d (n+1) = d n := by
    have ha := h n hn
    have hb := h (n+1) (by omega)
    generalize hdn : d n = a
    generalize hds : d (n + 1) = b
    rw [hdn, hds] at ha
    rw [hds] at hb
    fin_cases a <;> fin_cases b <;> simp_all
  have hconst (n : ℕ) (hn : N ≤ n) : d n = d N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  have hn := h N le_rfl
  generalize he : d N = a
  fin_cases a
  · exact hNoZeroTail ⟨N, fun n hn ↦ (hconst n hn).trans he⟩
  · exact hn.1 he
  · exact hNoTwoTail ⟨N, fun n hn ↦ (hconst n hn).trans he⟩

/-- If the ternary digits are eventually neither all zero nor all two, the
pair of spacer-polynomial values at the prefixes tends to zero off the
trivial spectral parameter. -/
theorem tendsto_chaconDecayPair_ternary_prefix_zero {z : ℂ}
    (hz : ‖z‖ = 1) (hne : z ≠ 1) (m : ℕ → ℕ) (d : ℕ → Fin 3)
    (hm : ∀ n, m (n+1) = 3 * m n + (d n).val)
    (hNoZeroTail : ¬ ∃ N, ∀ n ≥ N, d n = 0)
    (hNoTwoTail : ¬ ∃ N, ∀ n ≥ N, d n = 2) :
    Tendsto (fun n ↦ chaconDecayPair z (m n)) atTop (𝓝 0) := by
  let f n := chaconDecayPair z (m n)
  let c := chaconDecayRatio z
  have hf : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    change chaconDecayPair z (m (n+1)) ≤ _
    rw [hm]
    exact chaconDecayPair_append_le hz (m n) (d n)
  have hB : BddBelow (range f) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact chaconDecayPair_nonneg z _⟩
  have hlim := tendsto_atTop_ciInf hf hB
  have hContract (N : ℕ) : ∃ k, f k ≤ c * f N := by
    obtain ⟨n, hn, h | h | h⟩ := exists_chacon_contraction_digits d hNoZeroTail hNoTwoTail N
    · refine ⟨n+1, ?_⟩
      have hEq : m (n+1) = 3 * m n + 1 := by rw [hm, h]; rfl
      calc
        f (n+1) ≤ c * f n := by
          change chaconDecayPair z (m (n+1)) ≤ _
          rw [hEq]
          exact chaconDecayPair_append_one hz _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf hn) (chaconDecayRatio_nonneg z)
    · refine ⟨n+1+1, ?_⟩
      have hEq : m (n+1+1) = 3 * (3 * m n) + 2 := by rw [hm, hm, h.1, h.2]; rfl
      calc
        f (n+1+1) ≤ c * f n := by
          change chaconDecayPair z (m (n+1+1)) ≤ _
          rw [hEq]
          exact chaconDecayPair_append_zero_two hz _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf hn) (chaconDecayRatio_nonneg z)
    · refine ⟨n+1+1, ?_⟩
      have hEq : m (n+1+1) = 3 * (3 * m n + 2) := by
        rw [hm, hm, h.1, h.2]
        simp
      calc
        f (n+1+1) ≤ c * f n := by
          change chaconDecayPair z (m (n+1+1)) ≤ _
          rw [hEq]
          exact chaconDecayPair_append_two_zero hz _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf hn) (chaconDecayRatio_nonneg z)
  have hI : (⨅ n, f n) ≤ c * (⨅ n, f n) := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.const_mul c)
    intro N
    obtain ⟨k, hk⟩ := hContract N
    exact (ciInf_le hB k).trans hk
  have hnonneg : 0 ≤ ⨅ n, f n := le_ciInf fun n ↦ chaconDecayPair_nonneg z _
  have hc : c < 1 := chaconDecayRatio_lt_one hz hne
  have hzero : (⨅ n, f n) = 0 := by nlinarith
  rw [hzero] at hlim
  exact hlim

end Mixing
end

/-! ## Mixing.ChaconDecayFunctionalCalculus -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Strong convergence of bounded spectral multipliers -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℤ →* (H ≃ₗᵢ[ℂ] H))

/-- The spectral value of the inverse generator. -/
noncomputable def chaconDecayParameter : C(RepresentationSpectrum U, ℂ) :=
  spectralCoefficient U (Multiplicative.ofAdd (-1))

theorem chaconDecayParameter_norm (z : RepresentationSpectrum U) :
    ‖chaconDecayParameter U z‖ = 1 :=
  Circle.norm_coe (spectralPointCharacter U z (Multiplicative.ofAdd (-1)))

private theorem chaconDecayParameter_bad_subsingleton :
    {z : RepresentationSpectrum U | chaconDecayParameter U z = 1}.Subsingleton := by
  intro z hz w hw
  apply spectralPointCharacter_injective U
  apply MonoidHom.ext
  intro g
  let a := Multiplicative.ofAdd (-1 : ℤ)
  have he : a ^ (-g.toAdd) = g := by
    change (-g.toAdd) • (-1 : ℤ) = g.toAdd
    simp
  have hw' : spectralPointCharacter U z a = spectralPointCharacter U w a := by
    apply Subtype.ext
    exact hz.trans hw.symm
  calc
    spectralPointCharacter U z g = spectralPointCharacter U z (a ^ (-g.toAdd)) :=
      congrArg (spectralPointCharacter U z) he.symm
    _ = spectralPointCharacter U w (a ^ (-g.toAdd)) := by simp only [map_zpow, hw']
    _ = spectralPointCharacter U w g := congrArg (spectralPointCharacter U w) he

private theorem chaconDecaySpectralMeasure_nullSingleton (hWeak : IsWeaklyMixing U) (x : H) :
    NullSingletonClass (vectorSpectralMeasure U x) := by
  let _ : Countable (Multiplicative ℤ) := by change Countable ℤ; infer_instance
  let _ := (isWeaklyMixing_iff_all_vector_measures_atomless U).mp hWeak x
  constructor
  intro z
  have h : (spectralPointDual U) ⁻¹' {spectralPointDual U z} = {z} := by
    ext w
    change spectralPointDual U w = spectralPointDual U z ↔ w = z
    exact (spectralPointDual_injective U).eq_iff
  rw [← h, ← Measure.map_apply (spectralPointDual_continuous U).measurable (measurableSet_singleton _)]
  change dualVectorSpectralMeasure U x {spectralPointDual U z} = 0
  exact measure_singleton (spectralPointDual U z)

/-- Bounded continuous spectral multipliers that tend to zero off the
trivial spectral character tend strongly to zero for weakly mixing actions. -/
theorem tendsto_chaconDecaySpectralCalculus_zero (hWeak : IsWeaklyMixing U)
    (x : H) (f : ℕ → C(RepresentationSpectrum U, ℂ))
    (hfBound : ∀ n z, ‖f n z‖ ≤ 1)
    (hfLim : ∀ z, chaconDecayParameter U z ≠ 1 → Tendsto (fun n ↦ f n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ spectralCalculus U (f n) x) atTop (𝓝 0) := by
  let μ := vectorSpectralMeasure U x
  let _ : NullSingletonClass μ := chaconDecaySpectralMeasure_nullSingleton U hWeak x
  have hbad : ∀ᵐ z ∂μ, chaconDecayParameter U z ≠ 1 := by
    apply ae_iff.mpr
    simpa only [not_not] using (chaconDecayParameter_bad_subsingleton U).measure_zero μ
  have hdc : Tendsto (fun n ↦ ∫ z, ‖f n z‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ _ : RepresentationSpectrum U, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · intro n
      exact ((f n).continuous.norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← one_pow 2]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfBound n z) _
    · exact hbad.mono fun z hz ↦ by
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hfLim z hz).norm.pow 2
  have heq (n : ℕ) :
      ‖spectralCalculus U (f n) x‖ ^ 2 = ∫ z, ‖f n z‖ ^ 2 ∂μ := by
    calc
      _ = (inner ℂ (spectralVectorLinear U x (f n)) (spectralVectorLinear U x (f n))).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (∫ z, f n z * conj (f n z) ∂μ).re := by
        rw [spectralVectorLinear_inner]
      _ = _ := by
        simp_rw [Complex.mul_conj, ← Complex.sq_norm]
        rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [integral_zero] at hdc
  simp_rw [← heq] at hdc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hdc

end Mixing
end

/-! ## Mixing.ChaconDecayOperators -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Chacon polynomial decay on the mean-zero Koopman space -/

section

open MeasureTheory Filter Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

local notation "𝓗" => meanZero chaconTowerSystem.measure
local notation "𝓤" => chaconTowerSystem.koopmanZeroRep

/-- The same height polynomial for positive and negative height limits.
The Boolean flag reverses the direction by taking the adjoint. -/
noncomputable def chaconDecayOperator (reverse : Bool) (m : ℕ) : 𝓗 →L[ℂ] 𝓗 :=
  if reverse then star (chaconHeightPolynomialOperatorZero m)
  else chaconHeightPolynomialOperatorZero m

section SpectralPolynomials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℤ →* (H ≃ₗᵢ[ℂ] H))

local notation "Σᵁ" => RepresentationSpectrum U

private noncomputable def chaconDecaySpectralPositive (m : ℕ) : C(Σᵁ, ℂ) :=
  Polynomial.aeval (chaconDecayParameter U) ((chaconPolynomial m).map (algebraMap ℝ ℂ))

private theorem chaconDecaySpectralPositive_apply (m : ℕ) (z : Σᵁ) :
    chaconDecaySpectralPositive U m z = chaconDecayValue (chaconDecayParameter U z) m := by
  change (ContinuousMap.evalStarAlgHom ℂ ℂ z).toAlgHom (chaconDecaySpectralPositive U m) = _
  rw [chaconDecaySpectralPositive,
    ← Polynomial.aeval_algHom_apply (ContinuousMap.evalStarAlgHom ℂ ℂ z).toAlgHom,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

private theorem spectralCalculus_chaconDecaySpectralPositive (m : ℕ) :
    spectralCalculus U (chaconDecaySpectralPositive U m) =
      Polynomial.aeval (linearRepresentation U (Multiplicative.ofAdd (-1)))
        ((chaconPolynomial m).map (algebraMap ℝ ℂ)) := by
  change (spectralCalculus U).toAlgHom (Polynomial.aeval (chaconDecayParameter U)
    ((chaconPolynomial m).map (algebraMap ℝ ℂ))) = _
  rw [← Polynomial.aeval_algHom_apply (spectralCalculus U).toAlgHom, chaconDecayParameter]
  change Polynomial.aeval (spectralCalculus U (spectralCoefficient U (Multiplicative.ofAdd (-1))))
    _ = _
  rw [spectralCalculus_spectralCoefficient]

private noncomputable def chaconDecaySpectral (reverse : Bool) (m : ℕ) : C(Σᵁ, ℂ) :=
  if reverse then star (chaconDecaySpectralPositive U m) else chaconDecaySpectralPositive U m

private theorem chaconDecaySpectral_norm_apply (reverse : Bool) (m : ℕ) (z : Σᵁ) :
    ‖chaconDecaySpectral U reverse m z‖ = ‖chaconDecayValue (chaconDecayParameter U z) m‖ := by
  cases reverse <;> simp [chaconDecaySpectral, chaconDecaySpectralPositive_apply, ContinuousMap.star_apply]

private theorem tendsto_spectral_ternary_prefix_zero (hWeak : IsWeaklyMixing U)
    (m : ℕ → ℕ) (d : ℕ → Fin 3)
    (hm : ∀ n, m (n+1) = 3 * m n + (d n).val)
    (hNoZeroTail : ¬ ∃ N, ∀ n ≥ N, d n = 0)
    (hNoTwoTail : ¬ ∃ N, ∀ n ≥ N, d n = 2)
    (adjacent reverse : Bool) (x : H) :
    Tendsto (fun n ↦ spectralCalculus U (chaconDecaySpectral U reverse
      (if adjacent then m n + 1 else m n)) x) atTop (𝓝 0) := by
  let f n := chaconDecaySpectral U reverse (if adjacent then m n + 1 else m n)
  have hnorm (n : ℕ) (z : Σᵁ) : ‖f n z‖ ≤ chaconDecayPair (chaconDecayParameter U z) (m n) := by
    dsimp only [f]
    rw [chaconDecaySpectral_norm_apply]
    cases adjacent
    · exact le_max_left ..
    · exact le_max_right ..
  exact tendsto_chaconDecaySpectralCalculus_zero U hWeak x f
    (fun n z ↦ (hnorm n z).trans (chaconDecayPair_le_one (chaconDecayParameter_norm U z) (m n)))
    (fun z hz ↦ by
      have hh := tendsto_chaconDecayPair_ternary_prefix_zero (chaconDecayParameter_norm U z) hz
        m d hm hNoZeroTail hNoTwoTail
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm n z))

private noncomputable def chaconDecaySpectralProduct (indices : List (Bool × ℕ)) :
    C(Σᵁ, ℂ) :=
  (indices.map fun j ↦ chaconDecaySpectral U j.1 j.2).prod

private theorem chaconDecaySpectralProduct_norm (indices : List (Bool × ℕ))
    (hpos : ∀ j ∈ indices, 0 < j.2) (z : Σᵁ) :
    ‖chaconDecaySpectralProduct U indices z‖ ≤
      (chaconDecayRatio (chaconDecayParameter U z)) ^ indices.length := by
  induction indices with
  | nil => simp [chaconDecaySpectralProduct, ContinuousMap.one_apply]
  | cons j js ih =>
    have hj := chaconDecayValue_norm_le_ratio (chaconDecayParameter_norm U z) _
      (hpos j (List.mem_cons_self ..))
    have hjs := ih (fun k hk ↦ hpos k (List.mem_cons_of_mem _ hk))
    change ‖(chaconDecaySpectral U j.1 j.2 * chaconDecaySpectralProduct U js) z‖ ≤ _
    rw [ContinuousMap.mul_apply, norm_mul, chaconDecaySpectral_norm_apply, List.length_cons, pow_succ']
    exact mul_le_mul hj hjs (norm_nonneg _) (chaconDecayRatio_nonneg _)

private theorem tendsto_spectralProduct_star_zero (hWeak : IsWeaklyMixing U)
    (indices : ℕ → List (Bool × ℕ)) (hpos : ∀ n j, j ∈ indices n → 0 < j.2)
    (hLength : Tendsto (fun n ↦ (indices n).length) atTop atTop) (x : H) :
    Tendsto (fun n ↦ spectralCalculus U (star (chaconDecaySpectralProduct U (indices n))) x) atTop (𝓝 0) := by
  let f n := star (chaconDecaySpectralProduct U (indices n))
  have hb (n : ℕ) (z : Σᵁ) :
      ‖f n z‖ ≤ (chaconDecayRatio (chaconDecayParameter U z)) ^ (indices n).length := by
    simpa only [f, ContinuousMap.star_apply, Complex.star_def, Complex.norm_conj] using
      chaconDecaySpectralProduct_norm U (indices n) (hpos n) z
  exact tendsto_chaconDecaySpectralCalculus_zero U hWeak x f
    (fun n z ↦ (hb n z).trans (pow_le_one₀ (chaconDecayRatio_nonneg _)
      (chaconDecayRatio_le_one (chaconDecayParameter_norm U z))))
    (fun z hz ↦ by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (chaconDecayRatio_nonneg _)
        (chaconDecayRatio_lt_one (chaconDecayParameter_norm U z) hz)).comp hLength
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
        (fun _ ↦ norm_nonneg _) (fun n ↦ hb n z))

end SpectralPolynomials

private theorem spectralCalculus_chaconDecaySpectral (reverse : Bool) (m : ℕ) :
    spectralCalculus 𝓤 (chaconDecaySpectral 𝓤 reverse m) = chaconDecayOperator reverse m := by
  have h : spectralCalculus 𝓤 (chaconDecaySpectralPositive 𝓤 m) =
      chaconHeightPolynomialOperatorZero m :=
    (spectralCalculus_chaconDecaySpectralPositive 𝓤 m).trans
      (chaconHeightPolynomialOperatorZero_eq_aeval m).symm
  cases reverse
  · exact h
  · change spectralCalculus 𝓤 (star (chaconDecaySpectralPositive 𝓤 m)) =
      star (chaconHeightPolynomialOperatorZero m)
    rw [map_star, h]

/-- Both of the neighboring Chacon polynomials act strongly as zero along
prefixes that do not end in either type of constant ternary tail. -/
theorem tendsto_chaconDecayOperator_ternary_prefix_zero (m : ℕ → ℕ) (d : ℕ → Fin 3)
    (hm : ∀ n, m (n+1) = 3 * m n + (d n).val)
    (hNoZeroTail : ¬ ∃ N, ∀ n ≥ N, d n = 0)
    (hNoTwoTail : ¬ ∃ N, ∀ n ≥ N, d n = 2)
    (adjacent reverse : Bool) (x : 𝓗) :
    Tendsto (fun n ↦ chaconDecayOperator reverse (if adjacent then m n + 1 else m n) x) atTop
      (𝓝 0) := by
  simpa only [spectralCalculus_chaconDecaySpectral] using
    tendsto_spectral_ternary_prefix_zero 𝓤 chaconTower_isWeaklyMixing m d hm hNoZeroTail hNoTwoTail
      adjacent reverse x

/-- A product of specified positive-height polynomials or their adjoints. -/
noncomputable def chaconDecayProduct (indices : List (Bool × ℕ)) : 𝓗 →L[ℂ] 𝓗 :=
  (indices.map fun j ↦ chaconDecayOperator j.1 j.2).prod

private theorem spectralCalculus_chaconDecaySpectralProduct (indices : List (Bool × ℕ)) :
    spectralCalculus 𝓤 (chaconDecaySpectralProduct 𝓤 indices) = chaconDecayProduct indices := by
  induction indices with
  | nil => simp [chaconDecaySpectralProduct, chaconDecayProduct]
  | cons j js ih =>
    simp only [chaconDecaySpectralProduct, chaconDecayProduct, List.map_cons, List.prod_cons,
      map_mul, spectralCalculus_chaconDecaySpectral] at ih ⊢
    rw [ih]

/-- Long products of signed positive-height polynomials have adjoints tending
strongly to zero on the mean-zero Koopman space, uniformly in the choices
of their degrees and signs. -/
theorem tendsto_chaconDecayProduct_adjoint_zero (indices : ℕ → List (Bool × ℕ))
    (hpos : ∀ n j, j ∈ indices n → 0 < j.2)
    (hLength : Tendsto (fun n ↦ (indices n).length) atTop atTop) (x : 𝓗) :
    Tendsto (fun n ↦ (star (chaconDecayProduct (indices n))) x) atTop (𝓝 0) := by
  simpa only [map_star, spectralCalculus_chaconDecaySpectralProduct] using
    tendsto_spectralProduct_star_zero 𝓤 chaconTower_isWeaklyMixing indices hpos hLength x

end Mixing
end

/-! ## Mixing.ChaconDecayTermination -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Termination of the Chacon weak-limit factorization -/

section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

local notation "𝓗" => meanZero chaconTowerSystem.measure
local notation "𝓤" => chaconTowerSystem.koopmanZeroRep
local notation "ℤₘ" => Multiplicative ℤ

private theorem chaconDecay_ultrafilterOperator_pure (g : ℤₘ) :
    ultrafilterOperator 𝓤 (pure g) = linearRepresentation 𝓤 g := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff 𝓤 (pure g) x y)
    (tendsto_pure_nhds _ _)

/-- The polynomial of either signed tower-height limit is injective on
the mean-zero space. -/
theorem chaconDecayOperator_injective (reverse : Bool) (m : ℕ) :
    Function.Injective (chaconDecayOperator reverse m) := by
  cases reverse
  · exact chaconHeightPolynomialOperatorZero_injective m
  · let q : Ultrafilter ℕ := Ultrafilter.of atTop
    have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have hN : IsStarNormal (chaconHeightPolynomialOperatorZero m) := by
      rw [← ultrafilterOperator_chaconHeight_zero m q hq]
      exact ultrafilterOperator_normal 𝓤 _
    change Function.Injective (chaconHeightPolynomialOperatorZero m).adjoint
    apply LinearMap.ker_eq_bot.mp
    change (chaconHeightPolynomialOperatorZero m).adjoint.ker = ⊥
    rw [(normal_ker_adjoint_ker_pow _ hN (n := 1) (by decide)).1]
    exact LinearMap.ker_eq_bot.mpr (chaconHeightPolynomialOperatorZero_injective m)

theorem chaconDecayProduct_injective (indices : List (Bool × ℕ)) :
    Function.Injective (chaconDecayProduct indices) := by
  induction indices with
  | nil =>
    change Function.Injective (id : 𝓗 → 𝓗)
    exact Function.injective_id
  | cons j js ih =>
    change Function.Injective (chaconDecayOperator j.1 j.2 ∘ chaconDecayProduct js)
    exact (chaconDecayOperator_injective j.1 j.2).comp ih

/-- If every nonzero free limit splits off one signed positive-height
polynomial, then the weak limit is zero or a finite product followed by a
single power. Iterating indefinitely forces zero by spectral decay. -/
theorem chaconDecay_classification_of_extraction
    (hstep : ∀ p : Ultrafilter ℤₘ, p ∈ freeUltrafilters ℤₘ →
      ultrafilterOperator 𝓤 p ≠ 0 →
        ∃ (reverse : Bool) (m : ℕ) (q : Ultrafilter ℤₘ), 0 < m ∧
          ultrafilterOperator 𝓤 p = chaconDecayOperator reverse m * ultrafilterOperator 𝓤 q)
    (p : Ultrafilter ℤₘ) :
    ultrafilterOperator 𝓤 p = 0 ∨
      ∃ (indices : List (Bool × ℕ)) (g : ℤₘ),
        (∀ j ∈ indices, 0 < j.2) ∧
        ultrafilterOperator 𝓤 p = chaconDecayProduct indices * linearRepresentation 𝓤 g := by
  let FiniteProduct (p : Ultrafilter ℤₘ) := ∃ (indices : List (Bool × ℕ)) (g : ℤₘ),
    (∀ j ∈ indices, 0 < j.2) ∧
    ultrafilterOperator 𝓤 p = chaconDecayProduct indices * linearRepresentation 𝓤 g
  let Bad (p : Ultrafilter ℤₘ) := ultrafilterOperator 𝓤 p ≠ 0 ∧ ¬ FiniteProduct p
  change ultrafilterOperator 𝓤 p = 0 ∨ FiniteProduct p
  by_contra! hp
  have hfree (q : Ultrafilter ℤₘ) (hq : Bad q) : q ∈ freeUltrafilters ℤₘ := by
    rcases q.le_cofinite_or_eq_pure with h | ⟨g, rfl⟩
    · exact h
    · exact (hq.2 ⟨[], g, by simp, by
        rw [chaconDecay_ultrafilterOperator_pure]; simp [chaconDecayProduct]⟩).elim
  have hIter (n : ℕ) (p : Ultrafilter ℤₘ) (hp : Bad p) :
      ∃ (l : List (Bool × ℕ)) (q : Ultrafilter ℤₘ), l.length = n ∧
        (∀ j ∈ l, 0 < j.2) ∧ Bad q ∧
        ultrafilterOperator 𝓤 p = chaconDecayProduct l * ultrafilterOperator 𝓤 q := by
    induction n generalizing p with
    | zero =>
      refine ⟨[], p, rfl, by simp, hp, ?_⟩
      simp [chaconDecayProduct]
    | succ n ih =>
      obtain ⟨b, m, q, hm, he⟩ := hstep p (hfree p hp) hp.1
      have hq : Bad q := by
        refine ⟨fun h ↦ hp.1 (by rw [he, h, mul_zero]), ?_⟩
        rintro ⟨l, a, hl, heq⟩
        refine hp.2 ⟨(b, m) :: l, a, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hm
          · exact hl j hj
        · rw [he, heq]
          simp only [chaconDecayProduct, List.map_cons, List.prod_cons, mul_assoc]
      obtain ⟨l, r, hlen, hl, hr, hEq⟩ := ih q hq
      refine ⟨(b, m) :: l, r, by simp [hlen], ?_, hr, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hm
        · exact hl j hj
      · rw [he, hEq]
        simp only [chaconDecayProduct, List.map_cons, List.prod_cons, mul_assoc]
  choose l q hlen hpos hBad hEq using fun n ↦ hIter n p hp
  have hZero : ultrafilterOperator 𝓤 p = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [zero_apply, inner_zero_right]
    have hLimit := (tendsto_chaconDecayProduct_adjoint_zero l hpos
      (by simp only [hlen]; exact tendsto_id) x).norm.mul_const ‖y‖
    simp only [norm_zero, zero_mul] at hLimit
    have hBound (n : ℕ) :
        ‖⟪x, ultrafilterOperator 𝓤 p y⟫_ℂ‖ ≤ ‖(star (chaconDecayProduct (l n))) x‖ * ‖y‖ := by
      rw [hEq n, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left]
      apply (norm_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ultrafilterOperator_norm_le_one 𝓤 (q n)))
    exact norm_eq_zero.mp
      (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit hBound) (norm_nonneg _))
  exact hp.1 hZero

/-- The Chacon conclusion of Example 2, reduced to one signed height
factorization step for the nonzero free limits. -/
theorem example2_chaconTower_of_height_extraction
    (hstep : ∀ p : Ultrafilter ℤₘ, p ∈ freeUltrafilters ℤₘ →
      ultrafilterOperator 𝓤 p ≠ 0 →
        ∃ (reverse : Bool) (m : ℕ) (q : Ultrafilter ℤₘ), 0 < m ∧
          ultrafilterOperator 𝓤 p = chaconDecayOperator reverse m * ultrafilterOperator 𝓤 q)
    (p : Ultrafilter ℤₘ) :
    chaconTowerSystem.IsUMixing {p} ∨
      (chaconTowerSystem.generatedSigma {p} = (inferInstance : MeasurableSpace (ChaconOdometer × Bool)) ∧
        ∀ {Y : Type*} [MeasurableSpace Y] (T : System ℤₘ Y), T.IsUMixing {p} →
          SpectrallyDisjoint 𝓤 T.koopmanZeroRep) := by
  rcases chaconDecay_classification_of_extraction hstep p with h | ⟨l, g, _, h⟩
  · left
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact h
  · right
    apply chaconTowerSystem.generated_and_spectrallyDisjoint_of_injective_limit p
    rw [h]
    exact (chaconDecayProduct_injective l).comp (𝓤 g).injective

end Mixing
end

/-! ## Mixing.ChaconDecayConvex -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # The finite convex combination in the Chacon example -/

section

open MeasureTheory Filter Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

local notation "𝓗" => meanZero chaconTowerSystem.measure
local notation "𝓤" => chaconTowerSystem.koopmanZeroRep
local notation "ℤₘ" => Multiplicative ℤ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite weighted sum of powers, with signed exponents. -/
noncomputable def chaconWeightedPowerSum (U : ℤₘ →* (H ≃ₗᵢ[ℂ] H))
    (l : List (ℝ × ℤ)) : H →L[ℂ] H :=
  (l.map fun w ↦ w.1 • linearRepresentation U (Multiplicative.ofAdd w.2)).sum

/-- The weights in a convex list of powers are nonnegative and add to one. -/
def ChaconConvexWeights (l : List (ℝ × ℤ)) : Prop :=
  (∀ w ∈ l, 0 ≤ w.1) ∧ (l.map Prod.fst).sum = 1

private def chaconConvolutionTerms (a b : List (ℝ × ℤ)) : List (ℝ × ℤ) :=
  a.flatMap fun x ↦ b.map fun y ↦ (x.1 * y.1, x.2 + y.2)

private theorem chaconConvolutionTerms_convex {a b : List (ℝ × ℤ)}
    (ha : ChaconConvexWeights a) (hb : ChaconConvexWeights b) :
    ChaconConvexWeights (chaconConvolutionTerms a b) := by
  constructor
  · intro w hw
    obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (ha.1 u hu) (hb.1 v hv)
  · have h (u : ℝ × ℤ) (b : List (ℝ × ℤ)) :
        ((b.map fun v ↦ (u.1 * v.1, u.2 + v.2)).map Prod.fst).sum =
          u.1 * (b.map Prod.fst).sum := by
      induction b with
      | nil => simp
      | cons v vs ih => simpa only [List.map_cons, List.sum_cons, mul_add] using congrArg (u.1 * v.1 + ·) ih
    have hsum (a : List (ℝ × ℤ)) :
        ((chaconConvolutionTerms a b).map Prod.fst).sum = (a.map Prod.fst).sum * (b.map Prod.fst).sum := by
      induction a with
      | nil => simp [chaconConvolutionTerms]
      | cons u us ih =>
        change (((b.map fun v ↦ (u.1 * v.1, u.2 + v.2)) ++ chaconConvolutionTerms us b).map
          Prod.fst).sum = _
        rw [List.map_append, List.sum_append, h, ih, List.map_cons, List.sum_cons, add_mul]
    rw [hsum, ha.2, hb.2, one_mul]

private theorem chaconWeightedPowerSum_convolution (U : ℤₘ →* (H ≃ₗᵢ[ℂ] H))
    (a b : List (ℝ × ℤ)) :
    chaconWeightedPowerSum U (chaconConvolutionTerms a b) =
      chaconWeightedPowerSum U a * chaconWeightedPowerSum U b := by
  have h (u : ℝ × ℤ) (b : List (ℝ × ℤ)) :
      chaconWeightedPowerSum U (b.map fun v ↦ (u.1 * v.1, u.2 + v.2)) =
        (u.1 • linearRepresentation U (Multiplicative.ofAdd u.2)) * chaconWeightedPowerSum U b := by
    induction b with
    | nil => simp [chaconWeightedPowerSum]
    | cons v vs ih =>
      change (u.1 * v.1) • linearRepresentation U (Multiplicative.ofAdd (u.2 + v.2)) +
        chaconWeightedPowerSum U (vs.map fun v ↦ (u.1 * v.1, u.2 + v.2)) =
        (u.1 • linearRepresentation U (Multiplicative.ofAdd u.2)) *
          (v.1 • linearRepresentation U (Multiplicative.ofAdd v.2) + chaconWeightedPowerSum U vs)
      rw [ih, mul_add, show Multiplicative.ofAdd (u.2 + v.2) =
        Multiplicative.ofAdd u.2 * Multiplicative.ofAdd v.2 from rfl, map_mul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm v.1 u.1]
  induction a with
  | nil => simp [chaconConvolutionTerms, chaconWeightedPowerSum]
  | cons u us ih =>
    change chaconWeightedPowerSum U ((b.map fun v ↦ (u.1 * v.1, u.2 + v.2)) ++
      chaconConvolutionTerms us b) =
      (u.1 • linearRepresentation U (Multiplicative.ofAdd u.2) + chaconWeightedPowerSum U us) *
        chaconWeightedPowerSum U b
    have happ (l₁ l₂ : List (ℝ × ℤ)) :
        chaconWeightedPowerSum U (l₁ ++ l₂) = chaconWeightedPowerSum U l₁ +
          chaconWeightedPowerSum U l₂ := by simp [chaconWeightedPowerSum]
    rw [happ, h, ih, add_mul]

private noncomputable def chaconHeightTerms (reverse : Bool) (m : ℕ) : List (ℝ × ℤ) :=
  (Finset.range (m+1)).toList.map fun k ↦
    (chaconSpacerProbability m k, if reverse then (k : ℤ) else -(k : ℤ))

private theorem chaconHeightTerms_convex (reverse : Bool) (m : ℕ) :
    ChaconConvexWeights (chaconHeightTerms reverse m) := by
  constructor
  · intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact measureReal_nonneg
  · simp only [chaconHeightTerms, List.map_map, Function.comp_apply, Finset.sum_map_toList]
    simpa only [chaconPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, chaconSpacerProbability] using
      chaconPolynomial_eval_one m

private theorem chaconWeightedPowerSum_height (reverse : Bool) (m : ℕ) :
    chaconWeightedPowerSum 𝓤 (chaconHeightTerms reverse m) = chaconDecayOperator reverse m := by
  cases reverse
  · simp only [chaconWeightedPowerSum, chaconHeightTerms, Bool.false_eq_true, ite_false, List.map_map,
      Function.comp_apply, Finset.sum_map_toList, chaconDecayOperator, chaconHeightPolynomialOperatorZero]
    rfl
  · simp only [chaconWeightedPowerSum, chaconHeightTerms, ite_true, List.map_map,
      Function.comp_apply, Finset.sum_map_toList, chaconDecayOperator, chaconHeightPolynomialOperatorZero]
    change _ = star (∑ k ∈ Finset.range (m+1),
      chaconSpacerProbability m k • linearRepresentation 𝓤 (Multiplicative.ofAdd (-(k : ℤ))))
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hReal (r : ℝ) (A : 𝓗 →L[ℂ] 𝓗) : star (r • A) = r • star A := by
      rw [← IsScalarTower.algebraMap_smul ℂ r A, star_smul]
      change conj (r : ℂ) • star A = r • star A
      rw [Complex.conj_ofReal]
      exact IsScalarTower.algebraMap_smul ℂ r (star A)
    rw [hReal, linearRepresentation_star]
    have hx : (Multiplicative.ofAdd (-(k : ℤ)))⁻¹ = Multiplicative.ofAdd (k : ℤ) := by
      change -(-(k : ℤ)) = (k : ℤ)
      rw [neg_neg]
    rw [hx]
    rfl

private theorem chaconDecayProduct_convex (indices : List (Bool × ℕ)) (g : ℤₘ) :
    ∃ l, ChaconConvexWeights l ∧
      chaconWeightedPowerSum 𝓤 l = chaconDecayProduct indices * linearRepresentation 𝓤 g := by
  induction indices with
  | nil =>
    refine ⟨[(1, g.toAdd)], by simp [ChaconConvexWeights], ?_⟩
    change (1 : ℝ) • linearRepresentation 𝓤 g + 0 = 1 * linearRepresentation 𝓤 g
    rw [one_smul, add_zero, one_mul]
  | cons j js ih =>
    obtain ⟨l, hl, he⟩ := ih
    refine ⟨chaconConvolutionTerms (chaconHeightTerms j.1 j.2) l,
      chaconConvolutionTerms_convex (chaconHeightTerms_convex j.1 j.2) hl, ?_⟩
    rw [chaconWeightedPowerSum_convolution, chaconWeightedPowerSum_height, he]
    change chaconDecayOperator j.1 j.2 * (chaconDecayProduct js * _) =
      (chaconDecayOperator j.1 j.2 * chaconDecayProduct js) * _
    rw [mul_assoc]

/-- The finite convex combination of powers in Example 2 on mean-zero L². -/
theorem chaconDecay_convex_of_extraction
    (hstep : ∀ p : Ultrafilter ℤₘ, p ∈ freeUltrafilters ℤₘ →
      ultrafilterOperator 𝓤 p ≠ 0 →
        ∃ (reverse : Bool) (m : ℕ) (q : Ultrafilter ℤₘ), 0 < m ∧
          ultrafilterOperator 𝓤 p = chaconDecayOperator reverse m * ultrafilterOperator 𝓤 q)
    (p : Ultrafilter ℤₘ) :
    ultrafilterOperator 𝓤 p = 0 ∨
      ∃ l, ChaconConvexWeights l ∧ ultrafilterOperator 𝓤 p = chaconWeightedPowerSum 𝓤 l := by
  rcases chaconDecay_classification_of_extraction hstep p with h | ⟨l, g, _, h⟩
  · exact Or.inl h
  · obtain ⟨a, ha, hA⟩ := chaconDecayProduct_convex l g
    exact Or.inr ⟨a, ha, h.trans hA.symm⟩

private theorem chaconWeightedPowerSum_meanZero (l : List (ℝ × ℤ)) (v : 𝓗) :
    chaconWeightedPowerSum chaconTowerSystem.koopmanRep l v =
      (chaconWeightedPowerSum 𝓤 l v : 𝓗) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    change j.1 • chaconTowerSystem.koopmanRep (Multiplicative.ofAdd j.2) (v : Lp ℂ 2 _) +
      chaconWeightedPowerSum chaconTowerSystem.koopmanRep js v =
        ((j.1 • 𝓤 (Multiplicative.ofAdd j.2) v + chaconWeightedPowerSum 𝓤 js v : 𝓗) :
          Lp ℂ 2 chaconTowerSystem.measure)
    rw [ih]
    rfl

private theorem chaconWeightedPowerSum_constantOne (l : List (ℝ × ℤ)) :
    chaconWeightedPowerSum chaconTowerSystem.koopmanRep l (constantOne chaconTowerSystem.measure) =
      (l.map Prod.fst).sum • constantOne chaconTowerSystem.measure := by
  induction l with
  | nil => simp [chaconWeightedPowerSum]
  | cons j js ih =>
    change j.1 • chaconTowerSystem.koopmanRep (Multiplicative.ofAdd j.2)
        (constantOne chaconTowerSystem.measure) +
      chaconWeightedPowerSum chaconTowerSystem.koopmanRep js (constantOne chaconTowerSystem.measure) =
        (j.1 + (js.map Prod.fst).sum) • constantOne chaconTowerSystem.measure
    have h := chaconTowerSystem.koopman_constantOne (Multiplicative.ofAdd j.2)
    change chaconTowerSystem.koopmanRep (Multiplicative.ofAdd j.2)
      (constantOne chaconTowerSystem.measure) = _ at h
    rw [h, ih, add_smul]

/-- The precise alternative in Example 2 on the full Koopman space:
the orthogonal projector onto constants or a finite convex combination of powers. -/
theorem chaconDecay_convex_full_of_extraction
    (hstep : ∀ p : Ultrafilter ℤₘ, p ∈ freeUltrafilters ℤₘ →
      ultrafilterOperator 𝓤 p ≠ 0 →
        ∃ (reverse : Bool) (m : ℕ) (q : Ultrafilter ℤₘ), 0 < m ∧
          ultrafilterOperator 𝓤 p = chaconDecayOperator reverse m * ultrafilterOperator 𝓤 q)
    (p : Ultrafilter ℤₘ) :
    let S := chaconTowerSystem
    ultrafilterOperator S.koopmanRep p =
      InnerProductSpace.rankOne ℂ (constantOne S.measure) (constantOne S.measure) ∨
      ∃ l, ChaconConvexWeights l ∧
        ultrafilterOperator S.koopmanRep p = chaconWeightedPowerSum S.koopmanRep l := by
  let S := chaconTowerSystem
  let A := ultrafilterOperator S.koopmanRep p
  let c := constantOne S.measure
  have hU : Intertwines 𝓤 S.koopmanRep (meanZero S.measure).subtypeL := fun _ _ ↦ rfl
  have hV (v : 𝓗) : A v = (ultrafilterOperator 𝓤 p v : 𝓗) := (hU.ultrafilter p v).symm
  have hC : A c = c := S.ultrafilterOperator_constantOne p
  rcases chaconDecay_convex_of_extraction hstep p with h | ⟨l, hl, h⟩
  · left
    apply ContinuousLinearMap.ext
    intro f
    let v := center S.measure f
    let t := inner ℂ c f
    have he : f = (v : Lp ℂ 2 S.measure) + t • c := eq_center_add S.measure f
    change A f = _
    rw [InnerProductSpace.rankOne_apply]
    change A f = t • c
    rw [he, map_add, map_smul, hC, hV, h]
    simp
  · right
    refine ⟨l, hl, ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    let v := center S.measure f
    let t := inner ℂ c f
    let B := chaconWeightedPowerSum S.koopmanRep l
    have he : f = (v : Lp ℂ 2 S.measure) + t • c := eq_center_add S.measure f
    have hBc : B c = c := by
      rw [chaconWeightedPowerSum_constantOne, hl.2, one_smul]
    have hBv : B v = A v := by
      rw [hV, h]
      exact chaconWeightedPowerSum_meanZero l v
    change A f = B f
    rw [he, map_add, map_add, map_smul, map_smul, hC, hBc, hBv]

end Mixing
end

/-! ## Mixing.ChaconMovingTailTests -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Tail independence with a test allowed to move inside a tower -/

section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A bounded moving test remains asymptotically independent of a tail event
after multiplication by any fixed integrable function, provided it agrees
with its prefix evaluation off events of vanishing probability. -/
theorem tendsto_chacon_moving_tail_error {A : Set ChaconOdometer} (hA : MeasurableSet A)
    {F : ChaconOdometer → ℂ} (hF : Integrable F chaconOdometerMeasure)
    (g : ℕ → ChaconOdometer → ℂ) (hgm : ∀ n, Measurable (g n))
    {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ n x, ‖g n x‖ ≤ D)
    (E : ℕ → Set ChaconOdometer) (hE : ∀ n, MeasurableSet (E n))
    (hprob : Tendsto (fun n ↦ chaconOdometerMeasure.real (E n)) atTop (𝓝 0))
    (hprefix : ∀ᶠ n in atTop, ∀ x ∉ E n, g n x = g n (chaconPrefix n x)) :
    Tendsto (fun n ↦
      (∫ x in chaconTail n ⁻¹' A, g n x * F x ∂chaconOdometerMeasure) -
        chaconOdometerMeasure.real A • (∫ x, g n x * F x ∂chaconOdometerMeasure)) atTop (𝓝 0) := by
  let μ := chaconOdometerMeasure
  let c := μ.real A
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := measureReal_le_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (8*(D+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨G, hFG, hG⟩ := hF.exists_boundedContinuous_integral_sub_le hη
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous G.continuous) η hη
  have hp : Tendsto (fun n : ℕ ↦ ((3 : ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbad : Tendsto (fun n ↦ (2*D*‖G‖) * μ.real (E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hprob.const_mul (2*D*‖G‖)
  filter_upwards [(tendsto_order.mp hp).2 δ hδ, (tendsto_order.mp hbad).2 (ε/8) (by linarith),
    hprefix] with n hn hsmall hsafe
  let f (x : ChaconOdometer) := g n x * F x
  let J (x : ChaconOdometer) := g n x * G x
  let Q := J ∘ chaconPrefix n
  let W := (E n).indicator (fun _ : ChaconOdometer ↦ (2*D*‖G‖ : ℝ))
  have hfi : Integrable f μ := by
    refine (hF.norm.const_mul D).mono' ((hgm n).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun x ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hgb n x) (norm_nonneg _)))
  have hQi : Integrable Q μ := by
    refine Integrable.of_bound (((hgm n).mul G.continuous.measurable).comp
      (measurable_chaconPrefix n)).aestronglyMeasurable (D*‖G‖) (ae_of_all _ fun x ↦ ?_)
    exact (norm_mul _ _).le.trans (mul_le_mul (hgb n _) (G.norm_coe_le_norm _) (norm_nonneg _) hD)
  have hWi : Integrable W μ := (integrable_const _).indicator (hE n)
  have hd (x : ChaconOdometer) : ‖G x - G (chaconPrefix n x)‖ ≤ η := by
    have he := hU (dist_chaconPrefix_le n x |>.trans_lt hn)
    simpa only [dist_eq_norm] using he.le
  have hnorm (x : ChaconOdometer) :
      ‖f x - Q x‖ ≤ D * (‖F x - G x‖ + η) + W x := by
    let y := chaconPrefix n x
    calc
      ‖f x - Q x‖ ≤ ‖g n x * F x - g n x * G y‖ + ‖g n x * G y - g n y * G y‖ := by
        change ‖g n x * F x - g n y * G y‖ ≤ _
        have h := dist_triangle (g n x * F x) (g n x * G y) (g n y * G y)
        simpa only [dist_eq_norm] using h
      _ ≤ D * (‖F x - G x‖ + η) + W x := by
        rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
        refine add_le_add (mul_le_mul (hgb n x) ?_ (norm_nonneg _) hD) ?_
        · have hh := dist_triangle (F x) (G x) (G y)
          simp only [dist_eq_norm] at hh
          exact hh.trans (add_le_add_right (hd x) _)
        · by_cases h : x ∈ E n
          · rw [show W x = 2*D*‖G‖ from indicator_of_mem h _]
            have hGG : ‖g n x - g n y‖ ≤ 2*D := by
              have hh := (norm_sub_le (g n x) (g n y)).trans (add_le_add (hgb n x) (hgb n y))
              linarith
            exact mul_le_mul hGG (G.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
          · rw [show W x = 0 from indicator_of_notMem h _,
              show g n x = g n y from hsafe x h, sub_self, norm_zero, zero_mul]
  have hcost : (∫ x, ‖f x - Q x‖ ∂μ) < 3*ε/8 := by
    let M (x : ChaconOdometer) := ‖F x - G x‖ + η
    have hMi : Integrable M μ := ((hF.sub hG).norm.add (integrable_const _))
    calc
      _ ≤ ∫ x, D * M x + W x ∂μ := integral_mono (hfi.sub hQi).norm
        ((hMi.const_mul D).add hWi) hnorm
      _ = D * ((∫ x, ‖F x - G x‖ ∂μ) + η) + (2*D*‖G‖)*μ.real (E n) := by
        rw [integral_add (hMi.const_mul D) hWi, integral_const_mul, show
          (∫ x, M x ∂μ) = (∫ x, ‖F x - G x‖ ∂μ) + η by
            change (∫ x, ‖(F - ⇑G) x‖ + η ∂μ) = _
            rw [integral_add (hF.sub hG).norm (integrable_const _), integral_const, probReal_univ, one_smul]
            rfl,
          integral_indicator_const _ (hE n), smul_eq_mul, mul_comm (μ.real (E n))]
      _ < 3*ε/8 := by
        have hηbound : D * (η+η) ≤ ε/4 := by
          dsimp [η]
          have hpos : 0 < 8*(D+1) := by positivity
          field_simp
          nlinarith
        have he₁ := mul_le_mul_of_nonneg_left (add_le_add_right hFG η) hD
        linarith only [he₁.trans hηbound, hsmall]
  let S := chaconTail n ⁻¹' A
  have hind : (∫ x in S, Q x ∂μ) = c • ∫ x, Q x ∂μ :=
    integral_chaconPrefix_tail_preimage n A hA J hQi
  have hsub : (∫ x in S, f x ∂μ) - c • (∫ x, f x ∂μ) =
      (∫ x in S, f x - Q x ∂μ) - c • (∫ x, f x - Q x ∂μ) := by
    rw [integral_sub hfi hQi, integral_sub hfi.integrableOn hQi.integrableOn, smul_sub, ← hind]
    abel
  have hL : ‖∫ x in S, f x - Q x ∂μ‖ < 3*ε/8 :=
    (norm_integral_le_integral_norm _).trans_lt
      ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hfi.sub hQi).norm).trans_lt hcost)
  have hR : ‖c • ∫ x, f x - Q x ∂μ‖ < 3*ε/8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans
      (norm_integral_le_integral_norm _)).trans_lt hcost
  rw [dist_zero_right]
  change ‖(∫ x in S, f x ∂μ) - c • (∫ x, f x ∂μ)‖ < ε
  rw [hsub]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- A fixed translation by a multiple of the prefix scale contributes
vanishing error even when the other test is moving. -/
theorem tendsto_chacon_moving_translate_error (m : ℕ) (A : Set ChaconOdometer)
    {F : ChaconOdometer → ℂ} (hF : Integrable F chaconOdometerMeasure)
    (g : ℕ → ChaconOdometer → ℂ) (hgm : ∀ n, Measurable (g n))
    {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ n x, ‖g n x‖ ≤ D) :
    Tendsto (fun n ↦
      (∫ x in chaconTail n ⁻¹' A, g n x * F (x + 3^n*m) ∂chaconOdometerMeasure) -
        (∫ x in chaconTail n ⁻¹' A, g n x * F x ∂chaconOdometerMeasure)) atTop (𝓝 0) := by
  have hgI (n : ℕ) (G : ChaconOdometer → ℂ) (hG : Integrable G chaconOdometerMeasure) :
      Integrable (fun x ↦ g n x * G x) chaconOdometerMeasure := by
    refine (hG.norm.const_mul D).mono' ((hgm n).aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hgb n x) (norm_nonneg _))
  have hlim : Tendsto (fun n ↦ D * ∫ x, ‖F (x + 3^n*m) - F x‖ ∂chaconOdometerMeasure)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_integral_norm_chaconTranslate m hF).const_mul D
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  let μ := chaconOdometerMeasure
  let S := chaconTail n ⁻¹' A
  let G (x : ChaconOdometer) := F (x + 3^n*m)
  have hG : Integrable G μ :=
    (chaconOdometer_translate_preserving (3^n*m)).integrable_comp_of_integrable hF
  change ‖(∫ x in S, g n x * G x ∂μ) - (∫ x in S, g n x * F x ∂μ)‖ ≤ _
  rw [← integral_sub (hgI n G hG).integrableOn (hgI n F hF).integrableOn]
  calc
    _ ≤ ∫ x in S, ‖g n x * G x - g n x * F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, D * ‖G x - F x‖ ∂μ := by
      have h₀ : Integrable (fun x ↦ ‖g n x * G x - g n x * F x‖) μ :=
        ((hgI n G hG).sub (hgI n F hF)).norm
      have h₁ : Integrable (fun x ↦ D * ‖G x - F x‖) μ := (hG.sub hF).norm.const_mul D
      refine integral_mono h₀.integrableOn h₁.integrableOn (fun x ↦ ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hgb n x) (norm_nonneg _)
    _ ≤ ∫ x, D * ‖G x - F x‖ ∂μ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ mul_nonneg hD (norm_nonneg _))
        ((hG.sub hF).norm.const_mul D)
    _ = _ := integral_const_mul _ _

/-- The polynomial error on either tower layer, even against a moving test
that agrees with its prefix evaluation outside a vanishing exceptional set. -/
theorem tendsto_chaconTowerOffset_moving_error (m : ℕ) (j : ℤ)
    {f : ChaconOdometer × Bool → ℂ} (hf : Measurable f) {C : ℝ} (hfb : ∀ x, ‖f x‖ ≤ C)
    (g : ℕ → ChaconOdometer → ℂ) (hgm : ∀ n, Measurable (g n))
    {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ n x, ‖g n x‖ ≤ D)
    (E : ℕ → Set ChaconOdometer) (hE : ∀ n, MeasurableSet (E n))
    (hprob : Tendsto (fun n ↦ chaconOdometerMeasure.real (E n)) atTop (𝓝 0))
    (hprefix : ∀ᶠ n in atTop, ∀ x ∉ E n, g n x = g n (chaconPrefix n x)) :
    Tendsto (fun n : ℕ ↦ (∫ x, g n x *
      f (chaconTowerSystem.act (Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ))
        (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂chaconOdometerMeasure) -
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g n x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)))
          (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂chaconOdometerMeasure)
        atTop (𝓝 0) := by
  let μ := chaconOdometerMeasure
  let A (k : ℕ) : Set ChaconOdometer := {x | chaconSpacerCount m x = k}
  let F (k : ℕ) (x : ChaconOdometer) :=
    f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)))
      (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false)))
  let I (k n : ℕ) := ∫ x in chaconTail n ⁻¹' A k, g n x * F k (x + 3^n*m) ∂μ
  let J (k n : ℕ) := μ.real (A k) • ∫ x, g n x * F k x ∂μ
  have hA (k : ℕ) : MeasurableSet (A k) :=
    measurable_chaconSpacerCount m (measurableSet_singleton _)
  have hF (k : ℕ) : Measurable (F k) :=
    hf.comp ((chaconTowerSystem.preserves _).measurable.comp
      ((chaconTowerSystem.preserves _).measurable.comp (measurable_id.prodMk measurable_const)))
  have hFi (k : ℕ) : Integrable (F k) μ :=
    Integrable.of_bound (hF k).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hfb _)
  have hlim (k : ℕ) : Tendsto (fun n ↦ I k n - J k n) atTop (𝓝 0) := by
    have h₁ := tendsto_chacon_moving_translate_error m (A k) (hFi k) g hgm hD hgb
    have h₂ := tendsto_chacon_moving_tail_error (hA k) (hFi k) g hgm hD hgb E hE hprob hprefix
    have he (n : ℕ) : (I k n - (∫ x in chaconTail n ⁻¹' A k, g n x * F k x ∂μ)) +
        ((∫ x in chaconTail n ⁻¹' A k, g n x * F k x ∂μ) - J k n) = I k n - J k n := by abel
    simpa only [zero_add] using (h₁.add h₂).congr he
  have he (n : ℕ) : ∑ k ∈ Finset.range (m+1), I k n =
      ∫ x, g n x * f (chaconTowerSystem.act (Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ))
        (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂μ := by
    unfold I
    rw [← Finset.sum_congr rfl (fun k _ ↦ integral_indicator (measurable_chaconTail n (hA k))),
      ← integral_finsetSum]
    · apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      have h := chaconSpacerCount_le m (chaconTail n x)
      simp only [Set.indicator, mem_preimage, A, mem_ofPred_eq, Finset.sum_ite_eq,
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h), ite_true, F, chaconTower_act_tail]
    · intro k _
      apply Integrable.indicator _ (measurable_chaconTail n (hA k))
      have hm : Measurable (fun x : ChaconOdometer ↦ F k (x + 3^n*m)) :=
        (hF k).comp (measurable_id.add measurable_const)
      exact Integrable.of_bound ((hgm n).mul hm).aestronglyMeasurable (D*C) (ae_of_all _ fun x ↦
        (norm_mul _ _).le.trans (mul_le_mul (hgb n x) (hfb _) (norm_nonneg _) hD))
  have h := tendsto_finsetSum (Finset.range (m+1)) (fun k _ ↦ hlim k)
  simpa only [Finset.sum_const_zero, Finset.sum_sub_distrib, he, J, A, F, chaconSpacerProbability] using h

end Mixing
end

/-! ## Mixing.ChaconMovingRemainders -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # The polynomial error for height multiples with sub-height remainders -/

section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem chacon_move_correlation (a r : ℤ)
    {f g : ChaconOdometer × Bool → ℂ} (hf : Measurable f) (hg : Measurable g) :
    (∫ x, g (chaconTowerSystem.act (Multiplicative.ofAdd (-r)) x) *
        f (chaconTowerSystem.act (Multiplicative.ofAdd a) x) ∂chaconTowerSystem.measure) =
      ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (a+r)) x) ∂chaconTowerSystem.measure := by
  let S := chaconTowerSystem
  let H (x : ChaconOdometer × Bool) := g (S.act (Multiplicative.ofAdd (-r)) x) *
    f (S.act (Multiplicative.ofAdd a) x)
  have hH : Measurable H := (hg.comp (S.preserves _).measurable).mul (hf.comp (S.preserves _).measurable)
  have h := integral_map (S.preserves (Multiplicative.ofAdd r)).measurable.aemeasurable
    (μ := S.measure) hH.aestronglyMeasurable
  rw [(S.preserves _).map_eq] at h
  change (∫ x, H x ∂S.measure) = _
  rw [h]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  have hcomp (b : ℤ) :
      S.act (Multiplicative.ofAdd b) (S.act (Multiplicative.ofAdd r) x) =
        S.act (Multiplicative.ofAdd (b+r)) x := by
    change (S.act (Multiplicative.ofAdd b) ∘ S.act (Multiplicative.ofAdd r)) x = _
    rw [← S.act_mul]
    rfl
  simp only [H, hcomp, neg_add_cancel, show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl,
    S.act_one, id_eq]
  rfl

/-- Moving remainder estimate for a fixed finite-prefix test on the first
coordinate of the correlation and an arbitrary bounded observable on the
second coordinate. The hypothesis is `|r_n|/h_n → 0`. -/
theorem tendsto_chaconTower_movingRemainder_error (m N : ℕ) (r : ℕ → ℤ)
    (hr : Tendsto (fun n ↦ ((r n).natAbs : ℝ) / chaconTowerHeight n) atTop (𝓝 0))
    {f g : ChaconOdometer × Bool → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hprefix : ∀ (x : ChaconOdometer) (b : Bool), g (x, b) = g (chaconPrefix N x, b))
    {C D : ℝ} (hD : 0 ≤ D) (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ D) :
    Tendsto (fun n : ℕ ↦ (∫ x, g x *
      f (chaconTowerSystem.act (Multiplicative.ofAdd ((m*chaconTowerHeight n : ℕ) + r n)) x)
        ∂chaconTowerSystem.measure) -
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)+r n)) x)
          ∂chaconTowerSystem.measure) atTop (𝓝 0) := by
  let S := chaconTowerSystem
  let μ := chaconOdometerMeasure
  let c := ((1 + μ chaconSpacer)⁻¹).toReal
  let E (n : ℕ) := chaconUnsafePrefix n (r n).natAbs
  let G (n : ℕ) (x : ChaconOdometer × Bool) := g (S.act (Multiplicative.ofAdd (-(r n))) x)
  let B (n : ℕ) (x : ChaconOdometer) := G n (x, false)
  let T (n : ℕ) := chaconSpacer.indicator (fun x : ChaconOdometer ↦ G n (x, true))
  have hG (n : ℕ) : Measurable (G n) := hg.comp (S.preserves _).measurable
  have hB (n : ℕ) : Measurable (B n) := (hG n).comp (measurable_id.prodMk measurable_const)
  have hT (n : ℕ) : Measurable (T n) :=
    ((hG n).comp (measurable_id.prodMk measurable_const)).indicator chaconSpacer_measurable
  have hTb (n : ℕ) (x : ChaconOdometer) : ‖T n x‖ ≤ D := by
    by_cases hx : x ∈ chaconSpacer
    · simpa only [T, indicator_of_mem hx] using hgb _
    · simpa only [T, indicator_of_notMem hx, norm_zero] using hD
  have hE (n : ℕ) : MeasurableSet (E n) := chaconUnsafePrefix_measurable _ _
  have hprob : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) :=
    tendsto_measureReal_chaconUnsafePrefix _ hr
  have hsafe (n : ℕ) (hn : N ≤ n) (x : ChaconOdometer) (hx : x ∉ E n) (b : Bool) :
      G n (x,b) = G n (chaconPrefix n x,b) := by
    apply chaconTower_safePrefix_test hn g hprefix (-(r n)) x _ b
    simpa only [Int.natAbs_neg] using hx
  have hbp : ∀ᶠ n in atTop, ∀ x ∉ E n, B n x = B n (chaconPrefix n x) :=
    (eventually_ge_atTop N).mono fun n hn x hx ↦ hsafe n hn x hx false
  have htp : ∀ᶠ n in atTop, ∀ x ∉ E n, T n x = T n (chaconPrefix n x) := by
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    let a := chaconPrefixIndex n x
    have ha : a+1 < 3^n := by
      have h : ¬(a < (r n).natAbs ∨ 3^n ≤ a+(r n).natAbs+1) := hx
      omega
    have he : chaconScaleBranch n a (chaconTail n x) = x := chaconScaleBranch_tail n x
    have hsp := chaconSpacer_scaleBranch_iff n a ha (chaconTail n x)
    rw [he] at hsp
    change x ∈ chaconSpacer ↔ chaconPrefix n x ∈ chaconSpacer at hsp
    simp only [T, Set.indicator, ← hsp, hsafe n hn x hx true]
  let M (j : ℤ) (q : ℕ → ChaconOdometer → ℂ) (n : ℕ) (a : ℤ) :=
    ∫ x, q n x * f (S.act (Multiplicative.ofAdd a) (S.act (Multiplicative.ofAdd j) (x,false))) ∂μ
  let a (n : ℕ) : ℤ := m*chaconTowerHeight n
  let J (n : ℕ) (k : ℤ) := ∫ x, G n x * f (S.act (Multiplicative.ofAdd k) x) ∂S.measure
  have hb := tendsto_chaconTowerOffset_moving_error m 0 hf hfb B hB hD
    (fun n x ↦ hgb _) E hE hprob hbp
  have ht := tendsto_chaconTowerOffset_moving_error m 1 hf hfb T hT hD hTb E hE hprob htp
  change Tendsto (fun n ↦ M 0 B n (a n) -
    ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 0 B n (-(k : ℤ))) atTop (𝓝 0) at hb
  change Tendsto (fun n ↦ M 1 T n (a n) -
    ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 1 T n (-(k : ℤ))) atTop (𝓝 0) at ht
  have hJ (n : ℕ) (k : ℤ) : J n k = c • (M 0 B n k + M 1 T n k) := by
    have hp : Measurable (fun x ↦ G n x * f (S.act (Multiplicative.ofAdd k) x)) :=
      (hG n).mul (hf.comp (S.preserves _).measurable)
    unfold J
    rw [integral_chaconTower_split hp (C := D*C) (fun x ↦
      (norm_mul _ _).le.trans (mul_le_mul (hgb _) (hfb _) (norm_nonneg _) hD))]
    congr 1
    have hBot : M 0 B n k = ∫ x, B n x * f (S.act (Multiplicative.ofAdd k) (x,false)) ∂μ := by
      unfold M
      rw [show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl, S.act_one]
      rfl
    rw [hBot]
    congr 1
    unfold M
    rw [← integral_indicator chaconSpacer_measurable]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : x ∈ chaconSpacer
    · simp only [indicator_of_mem h, T, S, chaconTower_bottom_step, h, ite_true]
    · simp only [indicator_of_notMem h, T, zero_mul]
  have hsum : Tendsto (fun n ↦ c •
      ((M 0 B n (a n) - ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 0 B n (-(k : ℤ))) +
        (M 1 T n (a n) - ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 1 T n (-(k : ℤ)))))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := tendsto_const_nhds
    simpa only [zero_add, smul_zero] using hc.smul (hb.add ht)
  have he (n : ℕ) :
      c • ((M 0 B n (a n) - ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 0 B n (-(k : ℤ))) +
        (M 1 T n (a n) - ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • M 1 T n (-(k : ℤ)))) =
      J n (a n) - ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • J n (-(k : ℤ)) := by
    simp only [hJ, smul_add, smul_sub, smul_comm (α := ℂ) _ c, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel
  have hmove (n : ℕ) (k : ℤ) : J n k =
      ∫ x, g x * f (S.act (Multiplicative.ofAdd (k+r n)) x) ∂S.measure :=
    chacon_move_correlation k (r n) hf hg
  change Tendsto (fun n : ℕ ↦ (∫ x, g x * f (S.act (Multiplicative.ofAdd (a n+r n)) x) ∂S.measure) -
    ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
      ∫ x, g x * f (S.act (Multiplicative.ofAdd (-(k : ℤ)+r n)) x) ∂S.measure) atTop (𝓝 0)
  simpa only [hmove] using hsum.congr he

end Mixing
end

/-! ## Mixing.ChaconRemainderOperator -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





section
noncomputable section
namespace Mixing

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The coefficient error for a height multiple and a moving remainder,
before taking the weak limit. -/
def chaconRemainderError (m n : ℕ) (r : ℤ)
    (f g : ChaconOdometer × Bool → ℂ) : ℂ :=
  let S := chaconTowerSystem
  (∫ x, g x * f (S.act (Multiplicative.ofAdd ((m*chaconTowerHeight n : ℕ) + r)) x) ∂S.measure) -
    ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
      ∫ x, g x * f (S.act (Multiplicative.ofAdd (-(k : ℤ)+r)) x) ∂S.measure

/-- A vanishing moving-remainder error for finite-prefix tests gives the
operator identity on all of mean-zero L². -/
theorem chaconUltrafilter_factor_of_prefix_error
    {I : Type*} (p : Ultrafilter I) (m : ℕ) (n : I → ℕ) (r : I → ℤ)
    (hErr : ∀ f g : ChaconPrefixObservable,
      Tendsto (fun j ↦ chaconRemainderError m (n j) (r j)
        (chaconCenteredObservable f) (chaconCenteredObservable g).conjugate)
        (p : Filter I) (𝓝 0)) :
    ultrafilterOperator chaconTowerSystem.koopmanZeroRep
      (p.map fun j ↦ Multiplicative.ofAdd ((m*chaconTowerHeight (n j) : ℕ) + r j)) =
      chaconHeightPolynomialOperatorZero m *
        ultrafilterOperator chaconTowerSystem.koopmanZeroRep (p.map (Multiplicative.ofAdd ∘ r)) := by
  let S := chaconTowerSystem
  let U := S.koopmanZeroRep
  let M := meanZero S.measure
  let s (j : I) := Multiplicative.ofAdd (r j)
  let t (j : I) := Multiplicative.ofAdd ((m*chaconTowerHeight (n j) : ℕ) + r j)
  let L := ultrafilterOperator U (p.map t)
  let R := ultrafilterOperator U (p.map s)
  let P := chaconHeightPolynomialOperatorZero m
  have h (X Y : ChaconPrefixObservable) :
      ⟪center S.measure (X.val.l2 S.measure), L (center S.measure (Y.val.l2 S.measure))⟫_ℂ =
        ⟪center S.measure (X.val.l2 S.measure), (P*R) (center S.measure (Y.val.l2 S.measure))⟫_ℂ := by
    let x := center S.measure (X.val.l2 S.measure)
    let y := center S.measure (Y.val.l2 S.measure)
    have hL : Tendsto (fun j ↦ ⟪x, U (t j) y⟫_ℂ) (p : Filter I) (𝓝 ⟪x, L y⟫_ℂ) :=
      (tendsto_ultrafilterOperator_coeff U (p.map t) x y).comp
        (show Tendsto t (p : Filter I) (p.map t : Filter _) from le_rfl)
    have hShift (k : ℕ) (v : M) :
        ⟪x, U (Multiplicative.ofAdd (-(k : ℤ))) v⟫_ℂ =
        ⟪U (Multiplicative.ofAdd (k : ℤ)) x, v⟫_ℂ := by
      let a := Multiplicative.ofAdd (k : ℤ)
      have he : U a (U a⁻¹ v) = v := by
        change (U a * U a⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      change ⟪x, U a⁻¹ v⟫_ℂ = _
      exact ((U a).inner_map_map x (U a⁻¹ v)).symm.trans
        (congrArg (fun z ↦ ⟪U a x, z⟫_ℂ) he)
    have hR (k : ℕ) :
        Tendsto (fun j ↦ ⟪x, U (Multiplicative.ofAdd (-(k : ℤ)+r j)) y⟫_ℂ)
          (p : Filter I) (𝓝 ⟪x, U (Multiplicative.ofAdd (-(k : ℤ))) (R y)⟫_ℂ) := by
      have he (j : I) : U (Multiplicative.ofAdd (-(k : ℤ)+r j)) y =
          U (Multiplicative.ofAdd (-(k : ℤ))) (U (s j) y) := by
        change U ((Multiplicative.ofAdd (-(k : ℤ))) * s j) y = _
        rw [map_mul]
        rfl
      simp_rw [he, hShift]
      exact (tendsto_ultrafilterOperator_coeff U (p.map s)
        (U (Multiplicative.ofAdd (k : ℤ)) x) y).comp
          (show Tendsto s (p : Filter I) (p.map s : Filter _) from le_rfl)
    let A (j : I) := ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
      ⟪x, U (Multiplicative.ofAdd (-(k : ℤ)+r j)) y⟫_ℂ
    have hP : Tendsto A (p : Filter I) (𝓝 ⟪x, (P*R) y⟫_ℂ) := by
      have hh := tendsto_finsetSum (Finset.range (m+1)) (fun k _ ↦
        (tendsto_const_nhds (x := chaconSpacerProbability m k)).smul (hR k))
      change Tendsto A _ (𝓝 _) at hh
      change Tendsto A _ (𝓝 ⟪x, P (R y)⟫_ℂ)
      convert hh using 2
      simp only [P, chaconHeightPolynomialOperatorZero, sum_apply, smul_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact inner_smul_right_eq_smul (𝕜 := ℂ) x (U (Multiplicative.ofAdd (-(k : ℤ))) (R y))
        (chaconSpacerProbability m k)
    have hE : Tendsto (fun j ↦ ⟪x, U (t j) y⟫_ℂ - A j) (p : Filter I) (𝓝 0) := by
      unfold A
      simp only [x, y, S, U, t, chaconCentered_prefix_coeff]
      exact hErr Y X
    have hc : Tendsto (fun j ↦ ⟪x, U (t j) y⟫_ℂ) (p : Filter I) (𝓝 ⟪x, (P*R) y⟫_ℂ) := by
      simpa only [sub_add_cancel, zero_add] using hE.add hP
    exact tendsto_nhds_unique hL hc
  apply ContinuousLinearMap.ext
  intro y
  apply (ext_iff_inner_left ℂ).2
  intro x
  exact denseRange_center_chaconPrefixObservable.induction_on₂
    (isClosed_eq (continuous_fst.inner (L.continuous.comp continuous_snd))
      (continuous_fst.inner ((P*R).continuous.comp continuous_snd))) h x y

end Mixing
end
end

/-! ## Mixing.ChaconScaleDecomposition -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # Scale decomposition for escaping times in Chacon's tower -/

section

open Filter Set
open scoped Topology

namespace Mixing

theorem chaconTowerHeight_pos (n : ℕ) : 0 < chaconTowerHeight n := by
  cases n <;> simp [chaconTowerHeight]

theorem chaconTowerHeight_strictMono : StrictMono chaconTowerHeight := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [chaconTowerHeight]
  omega

theorem le_chaconTowerHeight (n : ℕ) : n ≤ chaconTowerHeight n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simpa only [Nat.succ_eq_add_one] using
      (Nat.succ_le_of_lt (ih.trans_lt (chaconTowerHeight_strictMono n.lt_succ_self)))

theorem tendsto_chaconTowerHeight_atTop : Tendsto chaconTowerHeight atTop atTop :=
  tendsto_atTop_mono le_chaconTowerHeight tendsto_id

theorem chaconHeightScale_exists (k : ℕ) : ∃ n, k < chaconTowerHeight (n + 1) :=
  ⟨k, k.lt_succ_self.trans_le (le_chaconTowerHeight (k + 1))⟩

/-- The height interval containing a positive time, with zero assigned to scale zero. -/
noncomputable def chaconHeightScale (k : ℕ) : ℕ := Nat.find (chaconHeightScale_exists k)

theorem lt_succ_chaconHeightScale_height (k : ℕ) :
    k < chaconTowerHeight (chaconHeightScale k + 1) :=
  Nat.find_spec (chaconHeightScale_exists k)

theorem chaconHeightScale_height_le {k : ℕ} (hk : 0 < k) :
    chaconTowerHeight (chaconHeightScale k) ≤ k := by
  cases h : chaconHeightScale k with
  | zero => simpa only [chaconTowerHeight] using Nat.succ_le_of_lt hk
  | succ n =>
    have hn : n < chaconHeightScale k := h ▸ n.lt_succ_self
    exact le_of_not_gt (Nat.find_min (chaconHeightScale_exists k) hn)

theorem tendsto_chaconHeightScale_atTop : Tendsto chaconHeightScale atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (chaconTowerHeight n)] with k hk
  by_contra! h
  exact (lt_succ_chaconHeightScale_height k).not_ge
    ((chaconTowerHeight_strictMono.monotone (Nat.succ_le_of_lt h)).trans hk)

theorem chaconTowerHeight_add_real (n r : ℕ) :
    (chaconTowerHeight (n + r) : ℝ) =
      3 ^ r * (chaconTowerHeight n : ℝ) + (3 ^ r - 1) / 2 := by
  have h₁ : 2 * (chaconTowerHeight (n + r) : ℝ) + 1 = 3 ^ (n + r + 1) := by
    exact_mod_cast chaconTowerHeight_twice_add_one (n + r)
  have h₂ : 2 * (chaconTowerHeight n : ℝ) + 1 = 3 ^ (n + 1) := by
    exact_mod_cast chaconTowerHeight_twice_add_one n
  rw [show n + r + 1 = r + (n + 1) by omega, pow_add, ← h₂] at h₁
  linarith

/-- A positive time normalized by its containing Chacon tower height. -/
noncomputable def chaconScaleRatio (k : ℕ) : ℝ :=
  (k : ℝ) / (chaconTowerHeight (chaconHeightScale k) : ℝ)

theorem chaconScaleRatio_mem_Icc {k : ℕ} (hk : 0 < k) :
    chaconScaleRatio k ∈ Icc (1 : ℝ) 3 := by
  have hp : 0 < (chaconTowerHeight (chaconHeightScale k) : ℝ) := by
    exact_mod_cast chaconTowerHeight_pos (chaconHeightScale k)
  have hlt := lt_succ_chaconHeightScale_height k
  rw [chaconTowerHeight] at hlt
  unfold chaconScaleRatio
  exact ⟨(le_div_iff₀ hp).2 (by simpa only [one_mul] using
      (show (chaconTowerHeight (chaconHeightScale k) : ℝ) ≤ (k : ℝ) by
        exact_mod_cast chaconHeightScale_height_le hk)),
    (div_le_iff₀ hp).2 (by exact_mod_cast (show k ≤ 3 * chaconTowerHeight (chaconHeightScale k) by
      omega))⟩

/-- A free time filter gives a limit of the positive scale ratios. -/
theorem exists_chaconScaleRatio_tendsto {ι : Type*} (p : Ultrafilter ι) {k : ι → ℕ}
    (hk : Tendsto k p atTop) :
    ∃ τ ∈ Icc (1 : ℝ) 3, Tendsto (fun j ↦ chaconScaleRatio (k j)) p (𝓝 τ) := by
  have hp : ∀ᶠ j in (p : Filter ι), chaconScaleRatio (k j) ∈ Icc (1 : ℝ) 3 :=
    (hk.eventually (eventually_ge_atTop 1)).mono fun _ hj ↦ chaconScaleRatio_mem_Icc hj
  exact isCompact_Icc.ultrafilter_le_nhds (p.map (fun j ↦ chaconScaleRatio (k j)))
    (le_principal_iff.2 hp)

theorem tendsto_chaconScale_index_sub {ι : Type*} {F : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k F atTop) (r : ℕ) :
    Tendsto (fun j ↦ chaconHeightScale (k j) - r) F atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [(tendsto_chaconHeightScale_atTop.comp hk).eventually
    (eventually_ge_atTop (n + r))] with j h
  exact Nat.le_sub_of_add_le h

/-- Descending a fixed number of tower scales multiplies the limiting ratio
by the corresponding power of three. -/
theorem tendsto_chaconScaleRatio_sub {ι : Type*} {F : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k F atTop) {τ : ℝ}
    (hτ : Tendsto (fun j ↦ chaconScaleRatio (k j)) F (𝓝 τ)) (r : ℕ) :
    Tendsto (fun j ↦ (k j : ℝ) /
      (chaconTowerHeight (chaconHeightScale (k j) - r) : ℝ)) F (𝓝 (τ * 3 ^ r)) := by
  let n (j : ι) := chaconHeightScale (k j)
  let h (j : ι) := (chaconTowerHeight (n j - r) : ℝ)
  have hh : Tendsto h F atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_chaconTowerHeight_atTop.comp (tendsto_chaconScale_index_sub hk r))
  have he : Tendsto (fun j ↦ ((3 : ℝ) ^ r - 1) / 2 / h j) F (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hh).const_mul (((3 : ℝ) ^ r - 1) / 2)
  have hc : Tendsto (fun j ↦ 3 ^ r + ((3 : ℝ) ^ r - 1) / 2 / h j) F (𝓝 ((3 : ℝ) ^ r)) := by
    simpa only [add_zero] using he.const_add ((3 : ℝ) ^ r)
  refine (hτ.mul hc).congr' ?_
  filter_upwards [(tendsto_chaconHeightScale_atTop.comp hk).eventually
    (eventually_ge_atTop r)] with j hj
  have hcast : (chaconTowerHeight (n j) : ℝ) =
      3 ^ r * h j + (3 ^ r - 1) / 2 := by
    change r ≤ n j at hj
    have heq := chaconTowerHeight_add_real (n j - r) r
    rw [Nat.sub_add_cancel hj] at heq
    exact heq
  have hn : (chaconTowerHeight (n j) : ℝ) ≠ 0 := by
    exact_mod_cast (chaconTowerHeight_pos (n j)).ne'
  have hd : h j ≠ 0 := by
    unfold h
    exact_mod_cast (chaconTowerHeight_pos (n j - r)).ne'
  change (k j : ℝ) / (chaconTowerHeight (n j) : ℝ) *
    (3 ^ r + (3 ^ r - 1) / 2 / h j) = (k j : ℝ) / h j
  field_simp
  linarith only [congrArg (fun t : ℝ ↦ (k j : ℝ) * t) hcast]

/-- The quotient at a scale whose limiting ratio is strictly between two
consecutive integers eventually equals the integer part of that ratio. -/
theorem eventually_chaconHeight_div_eq {ι : Type*} {F : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k F atTop) {τ : ℝ}
    (hτ : Tendsto (fun j ↦ chaconScaleRatio (k j)) F (𝓝 τ)) {r m : ℕ}
    (hlo : (m : ℝ) < τ * 3 ^ r) (hhi : τ * 3 ^ r < m + 1) :
    ∀ᶠ j in F, k j / chaconTowerHeight (chaconHeightScale (k j) - r) = m := by
  have h := tendsto_chaconScaleRatio_sub hk hτ r
  filter_upwards [h.eventually (eventually_gt_nhds hlo),
    h.eventually (eventually_lt_nhds hhi)] with j h₀ h₁
  let b := chaconTowerHeight (chaconHeightScale (k j) - r)
  have hb : 0 < b := chaconTowerHeight_pos _
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have h₀' : m * b ≤ k j := by
    have hm : (m : ℝ) * b < k j := (lt_div_iff₀ hbr).mp h₀
    exact le_of_lt (by exact_mod_cast hm)
  have h₁' : k j < (m + 1) * b := by
    have hm : (k j : ℝ) < ((m : ℝ) + 1) * b := (div_lt_iff₀ hbr).mp h₁
    exact_mod_cast hm
  change k j / b = m
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).2 h₁'))
    ((Nat.le_div_iff_mul_le hb).2 h₀')

/-- At an integral limiting ratio, the signed remainder is sub-height. -/
theorem tendsto_chaconHeight_relative_remainder {ι : Type*} {F : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k F atTop) {τ : ℝ}
    (hτ : Tendsto (fun j ↦ chaconScaleRatio (k j)) F (𝓝 τ)) {r m : ℕ}
    (hm : τ * 3 ^ r = (m : ℝ)) :
    Tendsto (fun j ↦
      (((k j : ℤ) - m * chaconTowerHeight (chaconHeightScale (k j) - r)).natAbs : ℝ) /
        chaconTowerHeight (chaconHeightScale (k j) - r)) F (𝓝 0) := by
  have h := ((tendsto_chaconScaleRatio_sub hk hτ r).sub_const (m : ℝ)).abs
  rw [hm, sub_self, abs_zero] at h
  refine h.congr fun j ↦ ?_
  let b := chaconTowerHeight (chaconHeightScale (k j) - r)
  have hb : 0 < (b : ℝ) := by exact_mod_cast chaconTowerHeight_pos (chaconHeightScale (k j) - r)
  change |(k j : ℝ) / b - m| = (((k j : ℤ) - m * b).natAbs : ℝ) / b
  have he : (k j : ℝ) / b - m = ((k j : ℝ) - m * b) / b := by
    field_simp
  rw [he, abs_div, abs_of_pos hb]
  congr 1
  let z : ℤ := (k j : ℤ) - m * b
  have hcast : ((z.natAbs : ℤ) : ℝ) = |(z : ℝ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  simpa only [z, Int.cast_natCast, Int.cast_sub, Int.cast_mul] using hcast.symm

/-- Integer parts of the limiting normalized time at the successive scales. -/
noncomputable def chaconScaleCoefficient (τ : ℝ) (r : ℕ) : ℕ := ⌊τ * 3 ^ r⌋₊

theorem chaconScaleCoefficient_pos {τ : ℝ} (hτ : 1 ≤ τ) (r : ℕ) :
    0 < chaconScaleCoefficient τ r := by
  unfold chaconScaleCoefficient
  refine (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).2 ?_
  have hpow : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  simpa only [Nat.cast_one, one_mul] using mul_le_mul hτ hpow
    (by positivity : (0 : ℝ) ≤ 1) (zero_le_one.trans hτ)

theorem eventually_chaconHeight_div_eq_floor {ι : Type*} {F : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k F atTop) {τ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτ : Tendsto (fun j ↦ chaconScaleRatio (k j)) F (𝓝 τ)) (r : ℕ)
    (hn : ∀ m : ℕ, τ * 3 ^ r ≠ (m : ℝ)) :
    ∀ᶠ j in F, k j / chaconTowerHeight (chaconHeightScale (k j) - r) =
      chaconScaleCoefficient τ r := by
  apply eventually_chaconHeight_div_eq hk hτ
  · exact (Nat.floor_le (by positivity)).lt_of_ne (Ne.symm (hn _))
  · exact Nat.lt_floor_add_one _

/-- The next ternary digit read from the scale ratio. -/
noncomputable def chaconScaleDigit (τ : ℝ) (r : ℕ) : ℕ :=
  chaconScaleCoefficient τ (r + 1) - 3 * chaconScaleCoefficient τ r

theorem chaconScaleCoefficient_succ (τ : ℝ) (r : ℕ) (hτ : 0 ≤ τ) :
    chaconScaleCoefficient τ (r + 1) =
      3 * chaconScaleCoefficient τ r + chaconScaleDigit τ r := by
  unfold chaconScaleDigit
  rw [Nat.add_sub_of_le]
  have he : (↑(3 * chaconScaleCoefficient τ r) : ℝ) ≤ τ * 3 ^ (r + 1) := by
    rw [pow_succ]
    push_cast
    have hh : (chaconScaleCoefficient τ r : ℝ) ≤ τ * 3 ^ r :=
      Nat.floor_le (by positivity)
    linarith
  exact Nat.le_floor he

theorem chaconScaleDigit_le_two (τ : ℝ) (r : ℕ) (hτ : 0 ≤ τ) :
    chaconScaleDigit τ r ≤ 2 := by
  have hlt : τ * 3 ^ (r + 1) < (3 * chaconScaleCoefficient τ r + 3 : ℕ) := by
    rw [pow_succ]
    push_cast
    have hh : τ * 3 ^ r < (chaconScaleCoefficient τ r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have h : chaconScaleCoefficient τ (r + 1) < 3 * chaconScaleCoefficient τ r + 3 :=
    (Nat.floor_lt (by positivity)).2 hlt
  unfold chaconScaleDigit
  omega

/-- A tail consisting entirely of zeros or entirely of twos implies that
the normalized limit is integral at some scale. -/
theorem chaconScale_integral_of_constant_tail {τ : ℝ} (hτ : 0 ≤ τ) {d r : ℕ}
    (hd : d = 0 ∨ d = 2) (hTail : ∀ i ≥ r, chaconScaleDigit τ i = d) :
    ∃ m : ℕ, τ * 3 ^ r = (m : ℝ) := by
  let a := chaconScaleCoefficient τ
  have he (n : ℕ) : (a (r + n) : ℝ) + (d : ℝ) / 2 =
      3 ^ n * ((a r : ℝ) + (d : ℝ) / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := chaconScaleCoefficient_succ τ (r + n) hτ
      rw [hTail (r+n) (by omega)] at h
      have h' : (a (r + (n + 1)) : ℝ) = 3 * (a (r+n) : ℝ) + d := by
        exact_mod_cast h
      rw [h', pow_succ]
      linear_combination 3 * ih
  have hb : (0 : ℝ) ≤ (d : ℝ) / 2 ∧ (d : ℝ) / 2 ≤ 1 := by
    rcases hd with rfl | rfl <;> norm_num
  have hbound (n : ℕ) : |τ * 3 ^ r - ((a r : ℝ) + (d : ℝ) / 2)| ≤
      ((3 : ℝ)^n)⁻¹ := by
    have h₀ : (a (r+n) : ℝ) ≤ τ * (3 : ℝ) ^ (r+n) := Nat.floor_le (by positivity)
    have h₁ : τ * (3 : ℝ) ^ (r+n) < (a (r+n) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h : |τ * (3 : ℝ) ^ (r+n) - ((a (r+n) : ℝ) + (d : ℝ) / 2)| ≤ 1 :=
      abs_le.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [he, pow_add, show τ * ((3 : ℝ)^r * 3^n) -
        3^n * ((a r : ℝ) + (d : ℝ) / 2) =
        3^n * (τ * 3^r - ((a r : ℝ) + (d : ℝ) / 2)) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3^n), mul_comm] at h
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).2 h
  have ht : Tendsto (fun n : ℕ ↦ ((3 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  have hzero : |τ * 3 ^ r - ((a r : ℝ) + (d : ℝ) / 2)| = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hbound) (abs_nonneg _)
  have h := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  rcases hd with rfl | rfl
  · exact ⟨a r, by simpa using h⟩
  · exact ⟨a r + 1, by push_cast; norm_num at h; exact h⟩

/-- A ratio which is nonintegral at every scale has arbitrarily late
digits different from zero and arbitrarily late digits different from two. -/
theorem chaconScaleDigit_frequently_ne {τ : ℝ} (hτ : 0 ≤ τ)
    (hn : ∀ r m : ℕ, τ * 3 ^ r ≠ (m : ℝ)) {d : ℕ} (hd : d = 0 ∨ d = 2) :
    ∃ᶠ r : ℕ in atTop, chaconScaleDigit τ r ≠ d := by
  by_contra! hf
  obtain ⟨r, hr⟩ := eventually_atTop.1 hf
  obtain ⟨m, hm⟩ := chaconScale_integral_of_constant_tail hτ hd hr
  exact hn r m hm

end Mixing
end

/-! ## Mixing.ChaconScaleUltrafilters -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Reduction of free power limits to normalized natural times -/

section

open Filter Set
open scoped Topology

namespace Mixing

/-- Embed a natural time in the integer time group. -/
def chaconNaturalTime (j : ℕ) : Multiplicative ℤ := Multiplicative.ofAdd (j : ℤ)

theorem chaconNaturalTime_tendsto_cofinite : Tendsto chaconNaturalTime atTop cofinite := by
  have h : Function.Injective chaconNaturalTime := by
    intro i j hij
    exact Int.ofNat_inj.mp (congrArg Multiplicative.toAdd hij)
  simpa only [Nat.cofinite_eq_atTop] using h.tendsto_cofinite

/-- A free ultrafilter concentrated on nonnegative times is the image of a
free ultrafilter on the natural numbers. -/
theorem chaconNaturalTime_lift (p : Ultrafilter (Multiplicative ℤ))
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ))
    (hpos : {g : Multiplicative ℤ | 0 ≤ g.toAdd} ∈ p) :
    ∃ q : Ultrafilter ℕ, (q : Filter ℕ) ≤ atTop ∧ q.map chaconNaturalTime = p := by
  let t (g : Multiplicative ℤ) := g.toAdd.toNat
  let q := p.map t
  refine ⟨q, ?_, ?_⟩
  · change Tendsto t (p : Filter (Multiplicative ℤ)) atTop
    refine tendsto_atTop.2 (fun n ↦ ?_)
    have hinj : Function.Injective (Multiplicative.toAdd : Multiplicative ℤ → ℤ) :=
      fun _ _ h ↦ Multiplicative.ext h
    have hB : (Multiplicative.toAdd ⁻¹' Icc (0 : ℤ) (n : ℤ)).Finite :=
      (Set.finite_Icc _ _).preimage hinj.injOn
    filter_upwards [hpos, hp hB.compl_mem_cofinite] with g hg hng
    change 0 ≤ g.toAdd at hg
    have hng' : ¬(0 ≤ g.toAdd ∧ g.toAdd ≤ (n : ℤ)) := hng
    have hcast : (t g : ℤ) = g.toAdd := Int.toNat_of_nonneg hg
    omega
  · apply Ultrafilter.coe_inj.mp
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]
    have h : chaconNaturalTime ∘ t =ᶠ[(p : Filter (Multiplicative ℤ))] id := by
      filter_upwards [hpos] with g h
      exact Multiplicative.ext (Int.toNat_of_nonneg h)
    rw [Filter.map_congr h, Filter.map_id]

/-- Up to inversion, free integer time ultrafilters are lifted from
natural times. -/
theorem chaconNaturalTime_lift_or_inverse (p : Ultrafilter (Multiplicative ℤ))
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ)) :
    ∃ q : Ultrafilter ℕ, (q : Filter ℕ) ≤ atTop ∧
      (q.map chaconNaturalTime = p ∨ q.map chaconNaturalTime = inverseUltrafilter p) := by
  let S : Set (Multiplicative ℤ) := {g | 0 ≤ g.toAdd}
  rcases p.mem_or_compl_mem S with h | h
  · obtain ⟨q, hq, he⟩ := chaconNaturalTime_lift p hp h
    exact ⟨q, hq, Or.inl he⟩
  · have hInv : Function.Injective (Inv.inv : Multiplicative ℤ → Multiplicative ℤ) :=
      inv_injective
    have hp' : inverseUltrafilter p ∈ freeUltrafilters (Multiplicative ℤ) :=
      hInv.tendsto_cofinite.mono_left hp
    have h' : S ∈ inverseUltrafilter p := by
      change Inv.inv ⁻¹' S ∈ (p : Filter (Multiplicative ℤ))
      refine mem_of_superset h fun g hg ↦ ?_
      change ¬(0 ≤ g.toAdd) at hg
      change 0 ≤ -g.toAdd
      omega
    obtain ⟨q, hq, he⟩ := chaconNaturalTime_lift (inverseUltrafilter p) hp' h'
    exact ⟨q, hq, Or.inr he⟩

/-- The scale at a fixed depth below the largest Chacon tower height
smaller than the time. -/
noncomputable def chaconScaleLevel (r j : ℕ) : ℕ := chaconHeightScale j - r

/-- In the integral branch there is a fixed positive height multiple and
a signed sub-height error. In the other branch the successive quotient
coefficients are the ternary prefixes of a nonintegral limiting ratio. -/
theorem chaconNaturalTime_scale_dichotomy (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) :
    (∃ (m : ℕ) (n : ℕ → ℕ) (s : ℕ → ℤ), 0 < m ∧ Tendsto n q atTop ∧
      Tendsto (fun j ↦ ((s j).natAbs : ℝ) / chaconTowerHeight (n j)) q (𝓝 0) ∧
      ∀ j : ℕ, (j : ℤ) = (m * chaconTowerHeight (n j) : ℕ) + s j) ∨
    (∃ τ ∈ Icc (1 : ℝ) 3, (∀ r m : ℕ, τ * 3 ^ r ≠ (m : ℝ)) ∧
      ∀ r : ℕ, Tendsto (chaconScaleLevel r) q atTop ∧
        ∀ᶠ j in (q : Filter ℕ), j / chaconTowerHeight (chaconScaleLevel r j) =
          chaconScaleCoefficient τ r) := by
  have hid : Tendsto (fun j : ℕ ↦ j) q atTop := hq
  obtain ⟨τ, hτ, hlim⟩ := exists_chaconScaleRatio_tendsto q hid
  by_cases hInt : ∃ r m : ℕ, τ * 3 ^ r = (m : ℝ)
  · obtain ⟨r, m, hm⟩ := hInt
    have hp : m = chaconScaleCoefficient τ r := by
      rw [chaconScaleCoefficient, hm, Nat.floor_natCast]
    left
    refine ⟨m, chaconScaleLevel r, fun j ↦ (j : ℤ) - (m * chaconTowerHeight
      (chaconScaleLevel r j) : ℕ), ?_, tendsto_chaconScale_index_sub hid r, ?_, ?_⟩
    · rw [hp]
      exact chaconScaleCoefficient_pos hτ.1 r
    · simpa only [chaconScaleLevel, Nat.cast_mul] using
        tendsto_chaconHeight_relative_remainder hid hlim hm
    · intro j
      ring
  · right
    have hNon : ∀ r m : ℕ, τ * 3 ^ r ≠ (m : ℝ) :=
      fun r m h ↦ hInt ⟨r, m, h⟩
    refine ⟨τ, hτ, hNon, fun r ↦ ⟨tendsto_chaconScale_index_sub hid r, ?_⟩⟩
    exact eventually_chaconHeight_div_eq_floor hid (zero_le_one.trans hτ.1) hlim r (hNon r)

end Mixing
end

/-! ## Mixing.ChaconScalePeeling -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Extracting a signed height polynomial from a nonzero free limit -/

section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The approximation for an integral scale ratio needed to peel off
one height polynomial. -/
def ChaconSmallRemainderFactorization : Prop :=
  ∀ (q : Ultrafilter ℕ) (m : ℕ) (n : ℕ → ℕ) (s : ℕ → ℤ), Tendsto n q atTop →
    Tendsto (fun j ↦ ((s j).natAbs : ℝ) / chaconTowerHeight (n j)) q (𝓝 0) →
    let U := chaconTowerSystem.koopmanZeroRep
    ultrafilterOperator U (q.map (fun j ↦
      Multiplicative.ofAdd ((m * chaconTowerHeight (n j) : ℕ) + s j))) =
      chaconHeightPolynomialOperatorZero m *
        ultrafilterOperator U (q.map (Multiplicative.ofAdd ∘ s))

/-- The limiting operator is zero in the branch where no normalized
height ratio is integral. -/
def ChaconNonintegralScaleDecay : Prop :=
  ∀ (q : Ultrafilter ℕ), (q : Filter ℕ) ≤ atTop →
    ∀ τ ∈ Icc (1 : ℝ) 3, (∀ r m : ℕ, τ * 3 ^ r ≠ (m : ℝ)) →
      (∀ r : ℕ, Tendsto (chaconScaleLevel r) q atTop ∧
        ∀ᶠ j in (q : Filter ℕ), j / chaconTowerHeight (chaconScaleLevel r j) =
          chaconScaleCoefficient τ r) →
      ultrafilterOperator chaconTowerSystem.koopmanZeroRep (q.map chaconNaturalTime) = 0

/-- The integral branch factors through a positive height polynomial,
while the nonintegral branch vanishes under the decay estimate. -/
theorem chaconNaturalTime_zero_or_height_factor
    (hSmall : ChaconSmallRemainderFactorization) (hDecay : ChaconNonintegralScaleDecay)
    (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) :
    let U := chaconTowerSystem.koopmanZeroRep
    ultrafilterOperator U (q.map chaconNaturalTime) = 0 ∨
      ∃ (m : ℕ) (p' : Ultrafilter (Multiplicative ℤ)), 0 < m ∧
        ultrafilterOperator U (q.map chaconNaturalTime) =
          chaconHeightPolynomialOperatorZero m * ultrafilterOperator U p' := by
  rcases chaconNaturalTime_scale_dichotomy q hq with
    ⟨m, n, s, hm, hn, hs, htime⟩ | ⟨τ, hτ, hNon, hProfile⟩
  · have h := hSmall q m n s hn hs
    have he : (fun j ↦ Multiplicative.ofAdd ((m * chaconTowerHeight (n j) : ℕ) + s j)) =
        chaconNaturalTime := by
      funext j
      exact congrArg Multiplicative.ofAdd (htime j).symm
    simp only [he] at h
    exact Or.inr ⟨m, q.map (Multiplicative.ofAdd ∘ s), hm, h⟩
  · exact Or.inl (hDecay q hq τ hτ hNon hProfile)

/-- The sign indicates whether to take the adjoint of the polynomial
limit along positive heights. -/
noncomputable def chaconSignedHeightPolynomialOperatorZero (b : Bool) (m : ℕ) :
    meanZero chaconTowerSystem.measure →L[ℂ] meanZero chaconTowerSystem.measure :=
  if b then (chaconHeightPolynomialOperatorZero m).adjoint
  else chaconHeightPolynomialOperatorZero m

/-- A height polynomial commutes with every weak limit of powers. -/
theorem chaconHeightPolynomialOperatorZero_commute (m : ℕ) (p : Ultrafilter (Multiplicative ℤ)) :
    Commute (chaconHeightPolynomialOperatorZero m)
      (ultrafilterOperator chaconTowerSystem.koopmanZeroRep p) := by
  let q : Ultrafilter ℕ := Ultrafilter.of atTop
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  rw [← ultrafilterOperator_chaconHeight_zero m q hq]
  exact ultrafilterOperator_commute_pair _ _ _

/-- The positive and negative cases of the scale analysis give a signed
height factor for every nonzero free weak limit. -/
theorem chaconFree_zero_or_signed_height_factor
    (hSmall : ChaconSmallRemainderFactorization) (hDecay : ChaconNonintegralScaleDecay)
    (p : Ultrafilter (Multiplicative ℤ)) (hp : p ∈ freeUltrafilters (Multiplicative ℤ)) :
    let U := chaconTowerSystem.koopmanZeroRep
    ultrafilterOperator U p = 0 ∨
      ∃ (b : Bool) (m : ℕ) (p' : Ultrafilter (Multiplicative ℤ)), 0 < m ∧
        ultrafilterOperator U p =
          chaconSignedHeightPolynomialOperatorZero b m * ultrafilterOperator U p' := by
  let U := chaconTowerSystem.koopmanZeroRep
  obtain ⟨q, hq, hqLift⟩ := chaconNaturalTime_lift_or_inverse p hp
  have h := chaconNaturalTime_zero_or_height_factor hSmall hDecay q hq
  dsimp only at h
  rcases hqLift with he | he
  · rw [he] at h
    rcases h with hz | ⟨m, p', hm, hp'⟩
    · exact Or.inl hz
    · exact Or.inr ⟨false, m, p', hm,
        by simpa only [chaconSignedHeightPolynomialOperatorZero, Bool.false_eq_true, ite_false]
          using hp'⟩
  · rw [he, ultrafilterOperator_inverse] at h
    rcases h with hz | ⟨m, p', hm, hp'⟩
    · left
      have hs := congrArg star hz
      change star (star (ultrafilterOperator U p)) = star (0 : _ →L[ℂ] _) at hs
      simpa only [star_star, star_zero] using hs
    · right
      refine ⟨true, m, inverseUltrafilter p', hm, ?_⟩
      have hComm := chaconHeightPolynomialOperatorZero_commute m p'
      rw [hComm.eq] at hp'
      have hs := congrArg star hp'
      change star (star (ultrafilterOperator U p)) =
        star (ultrafilterOperator U p' * chaconHeightPolynomialOperatorZero m) at hs
      simpa only [star_star, star_mul, chaconSignedHeightPolynomialOperatorZero,
        ite_true, ultrafilterOperator_inverse, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_adjoint] using hs

end Mixing
end

/-! ## Mixing.ChaconScaleReindex -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Variable-scale reindexing of the moving-remainder estimate -/

section

open Filter Set MeasureTheory
open scoped Topology Classical ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The size of the remainder as a fraction of the height. -/
noncomputable def chaconRelativeRemainder (n : ℕ) (s : ℤ) : ℝ :=
  (s.natAbs : ℝ) / chaconTowerHeight n

/-- A moving-remainder estimate proved along all heights also holds along
any filter of heights tending to infinity. A bad sample would give a
counterexample along a strictly increasing sequence of heights, which
can be extended by zero remainders on unused heights. -/
theorem tendsto_chaconRelativeRemainder_reindex {ι Y : Type*} [PseudoMetricSpace Y]
    {F : Filter ι} {n : ι → ℕ} {s : ι → ℤ} (hn : Tendsto n F atTop)
    (hs : Tendsto (fun j ↦ chaconRelativeRemainder (n j) (s j)) F (𝓝 0))
    {P : ℕ → ℤ → Y} {y : Y}
    (h : ∀ r : ℕ → ℤ, Tendsto (fun k ↦ chaconRelativeRemainder k (r k)) atTop (𝓝 0) →
      Tendsto (fun k ↦ P k (r k)) atTop (𝓝 y)) :
    Tendsto (fun j ↦ P (n j) (s j)) F (𝓝 y) := by
  by_contra hFail
  have hBad : ∃ ε > 0, ∃ᶠ j in F, ε ≤ dist (P (n j) (s j)) y := by
    simpa only [Metric.tendsto_nhds, not_forall, not_eventually, not_lt, exists_prop]
      using hFail
  obtain ⟨ε, hε, hεBad⟩ := hBad
  have hSamples (k : ℕ) : ∃ j : ι, k ≤ n j ∧
      chaconRelativeRemainder (n j) (s j) < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (P (n j) (s j)) y := by
    have hLarge := hn.eventually (eventually_ge_atTop k)
    have hSmall := hs.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by
      positivity))
    obtain ⟨j, hBad, hL, hS⟩ := (hεBad.and_eventually (hLarge.and hSmall)).exists
    exact ⟨j, hL, hS, hBad⟩
  choose j hjN hjs hjBad using hSamples
  have hDepth : Tendsto (n ∘ j) atTop atTop :=
    tendsto_atTop_mono hjN tendsto_id
  have hRelative : Tendsto (fun k ↦ chaconRelativeRemainder (n (j k)) (s (j k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by unfold chaconRelativeRemainder; positivity)
      (fun k ↦ (hjs k).le)
  obtain ⟨φ, hφ, ht⟩ := strictMono_subseq_of_tendsto_atTop hDepth
  let t (i : ℕ) := n (j (φ i))
  have ht' : StrictMono t := ht
  let r (k : ℕ) := if hk : k ∈ Set.range t then s (j (φ (Classical.choose hk))) else 0
  have hr (i : ℕ) : r (t i) = s (j (φ i)) := by
    have hi : t i ∈ Set.range t := Set.mem_range_self i
    dsimp only [r]
    rw [dite_eq_left hi, ht'.injective (Classical.choose_spec hi)]
  have hRelative' : Tendsto (fun i ↦ chaconRelativeRemainder (t i) (s (j (φ i))))
      atTop (𝓝 0) := hRelative.comp hφ.tendsto_atTop
  have hR : Tendsto (fun k ↦ chaconRelativeRemainder k (r k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hRelative' δ hδ)
    filter_upwards [eventually_ge_atTop (t N)] with k hk
    by_cases hkt : k ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hkt
      rw [hr]
      exact hN i (ht'.le_iff_le.mp hk)
    · simpa only [r, dite_eq_right hkt, chaconRelativeRemainder, Int.natAbs_zero,
        Nat.cast_zero, zero_div, dist_self] using hδ
  have hY : Tendsto (fun i ↦ P (t i) (s (j (φ i)))) atTop (𝓝 y) := by
    have htP := (h r hR).comp ht'.tendsto_atTop
    change Tendsto (fun i ↦ P (t i) (r (t i))) atTop (𝓝 y) at htP
    simpa only [hr] using htP
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.1 hY) ε hε).exists
  exact (hjBad (φ i)).not_gt hi

/-- The moving-remainder correlation estimate with an arbitrary escaping
scale filter, applied to the actual Chacon tower. -/
theorem tendsto_chaconTower_movingRemainder_error_reindex {ι : Type*} {F : Filter ι}
    {n : ι → ℕ} {s : ι → ℤ} (hn : Tendsto n F atTop)
    (hs : Tendsto (fun j ↦ ((s j).natAbs : ℝ) / chaconTowerHeight (n j)) F (𝓝 0))
    (m N : ℕ) {f g : ChaconOdometer × Bool → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hprefix : ∀ (x : ChaconOdometer) (b : Bool), g (x, b) = g (chaconPrefix N x, b))
    {C D : ℝ} (hD : 0 ≤ D) (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ D) :
    Tendsto (fun j ↦ (∫ x, g x *
      f (chaconTowerSystem.act (Multiplicative.ofAdd ((m*chaconTowerHeight (n j) : ℕ) + s j)) x)
        ∂chaconTowerSystem.measure) -
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)+s j)) x)
          ∂chaconTowerSystem.measure) F (𝓝 0) := by
  let P (v : ℕ) (w : ℤ) := (∫ x, g x *
    f (chaconTowerSystem.act (Multiplicative.ofAdd ((m*chaconTowerHeight v : ℕ) + w)) x)
      ∂chaconTowerSystem.measure) -
      ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)+w)) x)
          ∂chaconTowerSystem.measure
  exact tendsto_chaconRelativeRemainder_reindex hn hs (P := P)
    (fun r hr ↦ tendsto_chaconTower_movingRemainder_error m N r hr hf hg hprefix hD hfb hgb)

end Mixing
end

/-! ## Mixing.ChaconScaleSignedFactor -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # The checked signed factorization along varying Chacon scales -/

section

open Filter MeasureTheory
open scoped Topology

namespace Mixing

/-- The moving-remainder estimate gives the required weak operator factor
for every integral normalized scale. -/
theorem chaconSmallRemainderFactorization_verified : ChaconSmallRemainderFactorization := by
  intro q m n s hn hs
  refine chaconUltrafilter_factor_of_prefix_error q m n s fun f g ↦ ?_
  let f' := chaconCenteredObservable f
  let g' := (chaconCenteredObservable g).conjugate
  obtain ⟨N, hN⟩ := chaconCenteredObservable_prefix g
  change Tendsto (fun j ↦ chaconRemainderError m (n j) (s j) f' g') (q : Filter ℕ) (𝓝 0)
  exact tendsto_chaconTower_movingRemainder_error_reindex hn hs m N
    f'.measurable g'.measurable
    (fun x b ↦ congrArg star (hN x b))
    g'.bound_nonneg f'.norm_le g'.norm_le

end Mixing
end

/-! ## Mixing.ChaconScaleClassification -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Exhausting all free limits of the concrete Chacon transformation -/

section

open Filter Set MeasureTheory
open scoped Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- At a nonintegral normalized limit, the adjacent polynomials decay
and the sub-height column bound forces the weak limit to vanish. -/
theorem chaconNonintegralScaleDecay_verified : ChaconNonintegralScaleDecay := by
  intro q _ τ hτ hNon hProfile
  have hτ₀ : 0 ≤ τ := zero_le_one.trans hτ.1
  let m := chaconScaleCoefficient τ
  let n := chaconScaleLevel
  let e (r j : ℕ) := j % chaconTowerHeight (n r j)
  have he (r : ℕ) : ∀ᶠ j in (q : Filter ℕ),
      e r j < chaconTowerHeight (n r j) ∧ j = m r * chaconTowerHeight (n r j) + e r j := by
    filter_upwards [(hProfile r).2] with j hj
    refine ⟨Nat.mod_lt _ (chaconTowerHeight_pos _), ?_⟩
    calc
      j = chaconTowerHeight (n r j) * (j / chaconTowerHeight (n r j)) + e r j :=
        (Nat.div_add_mod _ _).symm
      _ = m r * chaconTowerHeight (n r j) + e r j := by
        rw [show j / chaconTowerHeight (n r j) = m r from hj, Nat.mul_comm]
  let d (r : ℕ) : Fin 3 :=
    ⟨chaconScaleDigit τ r, Nat.lt_succ_of_le (chaconScaleDigit_le_two τ r hτ₀)⟩
  have hd (r : ℕ) : m (r + 1) = 3 * m r + (d r).val :=
    chaconScaleCoefficient_succ τ r hτ₀
  have h0 : ¬ ∃ N, ∀ r ≥ N, d r = 0 := by
    rintro ⟨N, hN⟩
    refine (chaconScaleDigit_frequently_ne hτ₀ hNon (Or.inl rfl)) ?_
    filter_upwards [eventually_ge_atTop N] with r hr
    exact fun hn ↦ hn (congrArg Fin.val (hN r hr))
  have h2 : ¬ ∃ N, ∀ r ≥ N, d r = 2 := by
    rintro ⟨N, hN⟩
    refine (chaconScaleDigit_frequently_ne hτ₀ hNon (Or.inr rfl)) ?_
    filter_upwards [eventually_ge_atTop N] with r hr
    exact fun hn ↦ hn (congrArg Fin.val (hN r hr))
  refine chaconUltrafilter_zero_of_subHeight_decompositions q id m n e
    (fun r ↦ (hProfile r).1) he fun v ↦ ?_
  exact ⟨tendsto_chaconDecayOperator_ternary_prefix_zero m d hd h0 h2 false false v,
    tendsto_chaconDecayOperator_ternary_prefix_zero m d hd h0 h2 true false v⟩

/-- Every free, nonzero Chacon weak limit splits off a positive-height
polynomial or its adjoint. -/
theorem chaconHeightExtraction_verified (p : Ultrafilter (Multiplicative ℤ))
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ))
    (hNZ : ultrafilterOperator chaconTowerSystem.koopmanZeroRep p ≠ 0) :
    ∃ (reverse : Bool) (m : ℕ) (q : Ultrafilter (Multiplicative ℤ)), 0 < m ∧
      ultrafilterOperator chaconTowerSystem.koopmanZeroRep p =
        chaconDecayOperator reverse m * ultrafilterOperator chaconTowerSystem.koopmanZeroRep q := by
  rcases chaconFree_zero_or_signed_height_factor chaconSmallRemainderFactorization_verified
      chaconNonintegralScaleDecay_verified p hp with hz | ⟨b, m, q, hm, he⟩
  · exact (hNZ hz).elim
  · exact ⟨b, m, q, hm,
      by simpa only [chaconSignedHeightPolynomialOperatorZero, chaconDecayOperator,
        ContinuousLinearMap.star_eq_adjoint] using he⟩

/-- The concrete Chacon system satisfies the mixing-or-generation
dichotomy and the accompanying spectral disjointness statement. -/
theorem example2_chaconTower (p : Ultrafilter (Multiplicative ℤ)) :
    chaconTowerSystem.IsUMixing {p} ∨
      (chaconTowerSystem.generatedSigma {p} = (inferInstance : MeasurableSpace (ChaconOdometer × Bool)) ∧
        ∀ {Y : Type*} [MeasurableSpace Y] (T : System (Multiplicative ℤ) Y), T.IsUMixing {p} →
          SpectrallyDisjoint chaconTowerSystem.koopmanZeroRep T.koopmanZeroRep) :=
  example2_chaconTower_of_height_extraction chaconHeightExtraction_verified p

/-- Every full Koopman weak limit of powers of Chacon's transformation is
the projection onto constants or a finite convex combination of powers. -/
theorem chaconTower_weakLimit_convex_powers (p : Ultrafilter (Multiplicative ℤ)) :
    let S := chaconTowerSystem
    ultrafilterOperator S.koopmanRep p =
      InnerProductSpace.rankOne ℂ (constantOne S.measure) (constantOne S.measure) ∨
      ∃ l, ChaconConvexWeights l ∧
        ultrafilterOperator S.koopmanRep p = chaconWeightedPowerSum S.koopmanRep l :=
  chaconDecay_convex_full_of_extraction chaconHeightExtraction_verified p

end Mixing
end
