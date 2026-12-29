/-
A rank-one probability-preserving transformation with simple Lebesgue spectrum
Standalone Lean certificate for Theorem 1.1.

Search for “## Palomar.Solution” for the statement in Mathlib terms and
“## RankOne.Data” for the start of the construction. Each heading names
the corresponding module in the companion project. The final section
contains the proof. No separate challenge file is needed.

Released under Apache-2.0. Includes modified OpenAI proof modules.
See README.txt and NOTICE for the proof guide and source credits.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! ## OAI.Analysis.Littlewood.ProductProbability -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uE uI

namespace AsymptoticallyMinimalLittlewood
namespace Nibble
open scoped BigOperators
open Finset

section ProductSpace
variable {E : Type uE} [Fintype E] [DecidableEq E]

def coinWeight (p : ℝ) (s : E → Bool) : ℝ :=
  ∏ e, if s e then p else 1 - p

def expectation (p : ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  ∑ s, coinWeight p s * f s

def noHit (A : Finset E) (s : E → Bool) : ℝ :=
  ∏ e ∈ A, if s e then 0 else 1

lemma expectation_prod (p : ℝ) (g : E → Bool → ℝ) :
    expectation p (fun s ↦ ∏ e, g e (s e)) =
      ∏ e, (p * g e true + (1 - p) * g e false) := by
  dsimp [expectation, coinWeight]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e b ↦ (if b then p else 1 - p) * g e b)]
  simp

lemma coinWeight_sum (p : ℝ) : (∑ s : E → Bool, coinWeight p s) = 1 := by
  have h := expectation_prod (E := E) p (fun _ _ ↦ 1)
  simpa [expectation] using h

omit [DecidableEq E] in
lemma coinWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : E → Bool) :
    0 ≤ coinWeight p s := by
  apply Finset.prod_nonneg
  intro e he
  split_ifs <;> linarith

lemma expectation_const (p c : ℝ) : expectation (E := E) p (fun _ ↦ c) = c := by
  simp only [expectation, ← Finset.sum_mul, coinWeight_sum, one_mul]

lemma expectation_add (p : ℝ) (f g : (E → Bool) → ℝ) :
    expectation p (fun s ↦ f s + g s) = expectation p f + expectation p g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

lemma expectation_sub (p : ℝ) (f g : (E → Bool) → ℝ) :
    expectation p (fun s ↦ f s - g s) = expectation p f - expectation p g := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

lemma expectation_mul_const (p : ℝ) (f : (E → Bool) → ℝ) (c : ℝ) :
    expectation p (fun s ↦ f s * c) = expectation p f * c := by
  simp [expectation, ← mul_assoc, Finset.sum_mul]

lemma expectation_const_mul (p c : ℝ) (f : (E → Bool) → ℝ) :
    expectation p (fun s ↦ c * f s) = c * expectation p f := by
  simpa only [mul_comm c] using expectation_mul_const p f c

lemma expectation_sum {I : Type uI} (p : ℝ) (S : Finset I) (f : I → (E → Bool) → ℝ) :
    expectation p (fun s ↦ ∑ i ∈ S, f i s) = ∑ i ∈ S, expectation p (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

lemma expectation_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (E → Bool) → ℝ} (h : ∀ s, f s ≤ g s) : expectation p f ≤ expectation p g := by
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (coinWeight_nonneg hp hp1 s)

lemma exists_le_expectation {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (E → Bool) → ℝ) : ∃ s, f s ≤ expectation p f := by
  by_contra h
  push Not at h
  have hh : expectation (E := E) p (fun _ ↦ expectation p f) < expectation p f := by
    apply Finset.sum_lt_sum
    · intro s hs
      exact mul_le_mul_of_nonneg_left (h s).le (coinWeight_nonneg hp hp1 s)
    · have hex : ∃ s : E → Bool, 0 < coinWeight p s := by
        by_contra hn
        push Not at hn
        have hz : (∑ s : E → Bool, coinWeight p s) ≤ 0 := Finset.sum_nonpos fun s _ ↦ hn s
        rw [coinWeight_sum] at hz
        linarith
      obtain ⟨s, hs⟩ := hex
      exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (h s) hs⟩
  rw [expectation_const] at hh
  exact (lt_irrefl _ hh)

lemma noHit_eq (A : Finset E) (s : E → Bool) :
    noHit A s = if ∀ e ∈ A, s e = false then 1 else 0 := by
  dsimp [noHit]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro e he
    simp [h e he]
  · push Not at h
    obtain ⟨e, he, hs⟩ := h
    apply Finset.prod_eq_zero he
    cases hh : s e <;> simp_all

lemma noHit_union (A B : Finset E) (s : E → Bool) :
    noHit (A ∪ B) s = noHit A s * noHit B s := by
  simp only [noHit_eq, Finset.mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

lemma expectation_noHit (p : ℝ) (A : Finset E) :
    expectation p (noHit A) = (1 - p) ^ A.card := by
  have heq (s : E → Bool) : noHit A s =
      ∏ e : E, if e ∈ A then (if s e then (0 : ℝ) else 1) else 1 := by
    rw [Finset.prod_ite_mem]
    simp [noHit]
  change expectation p (fun s ↦ noHit A s) = _
  simp_rw [heq]
  rw [expectation_prod p (fun e b ↦ if e ∈ A then (if b then (0 : ℝ) else 1) else 1)]
  calc
    _ = ∏ e : E, if e ∈ A then 1 - p else 1 := by
      apply Finset.prod_congr rfl
      intro e he
      by_cases h : e ∈ A <;> simp [h]
    _ = _ := by rw [Finset.prod_ite_mem]; simp

lemma one_sub_pow_le {p : ℝ} (_hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    1 - (1 - p) ^ n ≤ n * p := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -p) n
  simp only [← sub_eq_add_neg] at h
  linarith

lemma noHit_covariance_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset E) :
    expectation p (fun s ↦ noHit A s * noHit B s) -
      expectation p (noHit A) * expectation p (noHit B) ≤ p * (A ∩ B).card := by
  simp_rw [← noHit_union, expectation_noHit]
  rw [← pow_add]
  have hc := Finset.card_union_add_card_inter A B
  rw [← hc, pow_add]
  have hq : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hpow : (1 - p) ^ (A ∪ B).card ≤ 1 := pow_le_one₀ hq hq1
  have hdec : 0 ≤ 1 - (1 - p) ^ (A ∩ B).card := by
    linarith [pow_le_one₀ hq hq1 (n := (A ∩ B).card)]
  have hmul := mul_le_mul_of_nonneg_right hpow hdec
  have hh := one_sub_pow_le hp hp1 (A ∩ B).card
  nlinarith

/-- The second-moment estimate used for every residual degree. Each test set
has size at most L and each independent edge-bit occurs in at most K tests. -/
lemma noHit_sum_variance {I : Type uI} [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset I) (A : I → Finset E)
    {K L : ℝ} (hK0 : 0 ≤ K) (hL : ∀ i ∈ S, ((A i).card : ℝ) ≤ L)
    (hK : ∀ e, ((S.filter fun i ↦ e ∈ A i).card : ℝ) ≤ K) :
    let Y : (E → Bool) → ℝ := fun s ↦ ∑ i ∈ S, noHit (A i) s
    expectation p (fun s ↦ (Y s - expectation p Y) ^ 2) ≤
      p * S.card * L * K := by
  classical
  dsimp only
  let Y : (E → Bool) → ℝ := fun s ↦ ∑ i ∈ S, noHit (A i) s
  change expectation p (fun s ↦ (Y s - expectation p Y) ^ 2) ≤ _
  have hid : expectation p (fun s ↦ (Y s - expectation p Y) ^ 2) =
      expectation p (fun s ↦ Y s ^ 2) - expectation p Y ^ 2 := by
    simp_rw [sub_sq]
    rw [expectation_add, expectation_sub, expectation_const,
      expectation_mul_const, expectation_const_mul]
    ring
  rw [hid]
  have hsq (s : E → Bool) : Y s ^ 2 = ∑ i ∈ S, ∑ j ∈ S, noHit (A i) s * noHit (A j) s := by
    dsimp [Y]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  simp_rw [hsq, expectation_sum]
  have hmean : expectation p Y ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, expectation p (noHit (A i)) * expectation p (noHit (A j)) := by
    dsimp [Y]
    rw [expectation_sum, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [hmean, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, p * ((A i ∩ A j).card : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ noHit_covariance_le hp hp1 _ _
    _ ≤ ∑ i ∈ S, p * (L * K) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hp
      have hid' : (∑ j ∈ S, (A i ∩ A j).card) =
          ∑ e ∈ A i, (S.filter fun j ↦ e ∈ A j).card := by
        simp only [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      have hb : (∑ j ∈ S, ((A i ∩ A j).card : ℝ)) ≤ L * K := by
        have hcast : (∑ j ∈ S, ((A i ∩ A j).card : ℝ)) =
            ∑ e ∈ A i, ((S.filter fun j ↦ e ∈ A j).card : ℝ) := by exact_mod_cast hid'
        rw [hcast]
        calc
          _ ≤ ∑ _e ∈ A i, K := Finset.sum_le_sum fun e _ ↦ hK e
          _ = (A i).card * K := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hL i hi) hK0
      exact hb
    _ = _ := by simp; ring

lemma pow_bonferroni {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n - (1 - n * p) ≤ (n * p) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := one_sub_pow_le hp hp1 n
    have hstep := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1)
    have he := mul_nonneg hp (sq_nonneg ((n : ℝ) * p))
    rw [pow_succ]
    push_cast
    nlinarith [sq_nonneg p]

lemma markov_indicator {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (_ht : 0 ≤ t)
    (f : (E → Bool) → ℝ) (hf : ∀ s, 0 ≤ f s) :
    t * expectation p (fun s ↦ if t < f s then 1 else 0) ≤ expectation p f := by
  rw [← expectation_const_mul]
  apply expectation_mono hp hp1
  intro s
  split_ifs with h <;> simp_all
  exact h.le

lemma chebyshev_indicator {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (f : (E → Bool) → ℝ) :
    t ^ 2 * expectation p (fun s ↦ if t < |f s - expectation p f| then 1 else 0) ≤
      expectation p (fun s ↦ (f s - expectation p f) ^ 2) := by
  rw [← expectation_const_mul]
  apply expectation_mono hp hp1
  intro s
  split_ifs with h
  · simp only [mul_one]
    nlinarith [sq_abs (f s - expectation p f)]
  · simp only [mul_zero]
    positivity

lemma exists_of_three_bad_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q R : (E → Bool) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hP : expectation p (fun s ↦ if P s then 1 else 0) ≤ 1 / 4)
    (hQ : expectation p (fun s ↦ if Q s then 1 else 0) ≤ 1 / 4)
    (hR : expectation p (fun s ↦ if R s then 1 else 0) ≤ 1 / 4) :
    ∃ s, ¬ P s ∧ ¬ Q s ∧ ¬ R s := by
  obtain ⟨s, hs⟩ := exists_le_expectation hp hp1 (fun s ↦
    (if P s then (1 : ℝ) else 0) + (if Q s then 1 else 0) + (if R s then 1 else 0))
  rw [expectation_add, expectation_add] at hs
  refine ⟨s, ?_, ?_, ?_⟩ <;> intro h
  all_goals split_ifs at hs <;> linarith

lemma noHit_mean_error {I : Type uI} {p M B L : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 ≤ L)
    (S : Finset I) (A : I → Finset E)
    (hcard : ∀ i ∈ S, |((A i).card : ℝ) - M| ≤ B)
    (hupper : ∀ i ∈ S, ((A i).card : ℝ) ≤ L) :
    |expectation p (fun s ↦ ∑ i ∈ S, noHit (A i) s) - S.card * (1 - p * M)| ≤
      S.card * (p * B + (p * L)^2 / 2) := by
  rw [expectation_sum]
  have hc : (S.card : ℝ) * (1 - p * M) = ∑ _i ∈ S, (1 - p * M) := by simp; ring
  rw [hc, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |expectation p (noHit (A i)) - (1 - p * M)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (p * B + (p * L)^2/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [expectation_noHit]
      have hbon := pow_bonferroni hp hp1 (A i).card
      have hlo := one_sub_pow_le hp hp1 (A i).card
      have herr := hcard i hi
      have hbound := hupper i hi
      have hpv : 0 ≤ ((A i).card : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
      have hpl : ((A i).card : ℝ) * p ≤ L * p := mul_le_mul_of_nonneg_right hbound hp
      have hsq : (((A i).card : ℝ) * p)^2 ≤ (L*p)^2 := sq_le_sq₀ hpv (mul_nonneg hL hp) |>.mpr hpl
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp herr).1 hp
      have hM := mul_le_mul_of_nonneg_left (abs_le.mp herr).2 hp
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (p*L)]
    _ = _ := by simp; ring

/-- A Bernoulli indicator, for counting selected edges. -/
def selectedIndicator (e : E) (s : E → Bool) : ℝ := if s e then 1 else 0

omit [Fintype E] [DecidableEq E] in
lemma selectedIndicator_eq (e : E) (s : E → Bool) :
    selectedIndicator e s = 1 - noHit {e} s := by
  cases h : s e <;> simp [selectedIndicator, noHit, h]

omit [Fintype E] [DecidableEq E] in
lemma selectedIndicator_nonneg (e : E) (s : E → Bool) : 0 ≤ selectedIndicator e s := by
  dsimp [selectedIndicator]
  split_ifs <;> norm_num

lemma expectation_selected_mul (p : ℝ) (e f : E) (hef : e ≠ f) :
    expectation p (fun s ↦ selectedIndicator e s * selectedIndicator f s) = p^2 := by
  have heq (s : E → Bool) : selectedIndicator e s * selectedIndicator f s =
      1 - noHit {e} s - noHit {f} s + noHit ({e} ∪ {f}) s := by
    rw [noHit_union, selectedIndicator_eq, selectedIndicator_eq]
    ring
  simp_rw [heq]
  rw [expectation_add, expectation_sub, expectation_sub, expectation_const]
  simp only [expectation_noHit, Finset.card_singleton, pow_one]
  have hcard : ({e} ∪ {f} : Finset E).card = 2 := by simp [hef]
  rw [hcard]
  ring

/-- Simultaneous second-moment control of many local tests, one global test,
and a nonnegative collision count. No randomness remains in the conclusion. -/
lemma exists_controlled_outcome {I : Type uI} [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset I)
    (Y : I → (E → Bool) → ℝ) (Z W : (E → Bool) → ℝ)
    {V Vz M t b u c : ℝ} (ht : 0 < t) (hb : 0 < b) (hu : 0 < u) (hc : 0 < c)
    (hY : ∀ i ∈ U, expectation p (fun s ↦ (Y i s - expectation p (Y i))^2) ≤ V)
    (hZ : expectation p (fun s ↦ (Z s - expectation p Z)^2) ≤ Vz)
    (hW0 : ∀ s, 0 ≤ W s) (hW : expectation p W ≤ M)
    (hV : 4 * U.card * V ≤ t^2*b) (hVz : 4*Vz ≤ u^2) (hM : 4*M ≤ c) :
    ∃ s, (((U.filter fun i ↦ t < |Y i s - expectation p (Y i)|).card : ℝ) ≤ b) ∧
      |Z s - expectation p Z| ≤ u ∧ W s ≤ c := by
  classical
  let B : (E → Bool) → ℝ := fun s ↦
    ((U.filter fun i ↦ t < |Y i s - expectation p (Y i)|).card : ℝ)
  have hB0 (s : E → Bool) : 0 ≤ B s := Nat.cast_nonneg _
  have hB : t^2 * expectation p B ≤ U.card*V := by
    have heq : B = fun s ↦ ∑ i ∈ U, if t < |Y i s - expectation p (Y i)| then (1 : ℝ) else 0 := by
      funext s
      simp only [B, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq, expectation_sum, Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ U, V := Finset.sum_le_sum fun i hi ↦
        (chebyshev_indicator hp hp1 ht.le (Y i)).trans (hY i hi)
      _ = _ := by simp
  have hP : expectation p (fun s ↦ if b < B s then 1 else 0) ≤ 1/4 := by
    have hm := markov_indicator hp hp1 hb.le B hB0
    have he := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    have hpos : 0 < t^2*b := mul_pos (sq_pos_of_pos ht) hb
    nlinarith
  have hQ : expectation p (fun s ↦ if u < |Z s - expectation p Z| then 1 else 0) ≤ 1/4 := by
    have hh := (chebyshev_indicator hp hp1 hu.le Z).trans hZ
    have hpos := sq_pos_of_pos hu
    nlinarith
  have hR : expectation p (fun s ↦ if c < W s then 1 else 0) ≤ 1/4 := by
    have hh := (markov_indicator hp hp1 hc.le W hW0).trans hW
    nlinarith
  obtain ⟨s, hsP, hsQ, hsR⟩ := exists_of_three_bad_bounds hp hp1
    (fun s ↦ b < B s) (fun s ↦ u < |Z s - expectation p Z|) (fun s ↦ c < W s)
    hP hQ hR
  exact ⟨s, le_of_not_gt hsP, le_of_not_gt hsQ, le_of_not_gt hsR⟩

end ProductSpace

end Nibble
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Nibble -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uI uE uV

namespace AsymptoticallyMinimalLittlewood
namespace Nibble
open scoped BigOperators
open Finset
section SetUnions
variable {I : Type uI} {E : Type uE} [DecidableEq I] [DecidableEq E]

omit [DecidableEq I] in
lemma card_biUnion_upper (S : Finset I) (A : I → Finset E) {D : ℝ}
    (hD : ∀ i ∈ S, ((A i).card : ℝ) ≤ D) :
    ((S.biUnion A).card : ℝ) ≤ S.card * D := by
  calc
    _ ≤ ∑ i ∈ S, ((A i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, D := Finset.sum_le_sum hD
    _ = _ := by simp

lemma card_biUnion_lower (S : Finset I) (A : I → Finset E) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ C) :
    (∑ i ∈ S, ((A i).card : ℝ)) ≤ ((S.biUnion A).card : ℝ) + (S.card : ℝ) ^ 2 * C := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hiS : ∀ j ∈ S, ((A i ∩ A j).card : ℝ) ≤ C := fun j hj ↦
      hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by intro h; subst j; contradiction)
    have hh := card_biUnion_upper S (fun j ↦ A i ∩ A j) hiS
    rw [← Finset.inter_biUnion] at hh
    have hcard := Finset.card_union_add_card_inter (A i) (S.biUnion A)
    have hcard' : ((A i ∪ S.biUnion A).card : ℝ) + (A i ∩ S.biUnion A).card =
        (A i).card + (S.biUnion A).card := by exact_mod_cast hcard
    have hind := ih (fun j hj k hk hjk ↦
      hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
    rw [Finset.sum_insert hi, Finset.biUnion_insert, Finset.card_insert_of_notMem hi]
    push_cast
    nlinarith [show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _]

end SetUnions

section Hypergraph
variable {V : Type uV} {E : Type uE} [DecidableEq V] [Fintype E] [DecidableEq E]

def incident (S : Finset E) (A : E → Finset V) (v : V) : Finset E :=
  S.filter fun e ↦ v ∈ A e

def hits (S : Finset E) (A : E → Finset V) (W : Finset V) : Finset E :=
  W.biUnion (incident S A)

omit [Fintype E] [DecidableEq E] in
@[simp] lemma mem_incident (S : Finset E) (A : E → Finset V) (v : V) (e : E) :
    e ∈ incident S A v ↔ e ∈ S ∧ v ∈ A e := by simp [incident]

omit [Fintype E] in
@[simp] lemma mem_hits (S : Finset E) (A : E → Finset V) (W : Finset V) (e : E) :
    e ∈ hits S A W ↔ e ∈ S ∧ ∃ v ∈ W, v ∈ A e := by
  simp only [hits, Finset.mem_biUnion, mem_incident]
  aesop

omit [Fintype E] in
lemma hits_card_upper (S : Finset E) (A : E → Finset V) (W : Finset V) {D : ℝ}
    (hD : ∀ v ∈ W, ((incident S A v).card : ℝ) ≤ D) :
    ((hits S A W).card : ℝ) ≤ W.card * D := card_biUnion_upper W _ hD

omit [Fintype E] in
lemma hits_card_deviation (S : Finset E) (A : E → Finset V) (W : Finset V)
    {D e C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ v ∈ W, |((incident S A v).card : ℝ) - D| ≤ e)
    (hpair : ∀ v ∈ W, ∀ w ∈ W, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C) :
    |((hits S A W).card : ℝ) - W.card * D| ≤ W.card * e + (W.card : ℝ) ^ 2 * C := by
  have hupper := hits_card_upper S A W (D := D + e) (fun v hv ↦ by
    have := (abs_le.mp (hD v hv)).2
    linarith)
  have hlower := card_biUnion_lower W (incident S A) hC hpair
  have hsum : W.card * (D - e) ≤ ∑ v ∈ W, ((incident S A v).card : ℝ) := by
    calc
      _ = ∑ _v ∈ W, (D - e) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ by have := (abs_le.mp (hD v hv)).1; linarith
  change (∑ v ∈ W, ((incident S A v).card : ℝ)) ≤
    ((hits S A W).card : ℝ) + (W.card : ℝ)^2 * C at hlower
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (W.card : ℝ)) hC]

omit [Fintype E] in
lemma residual_test_frequency (S : Finset E) (A : E → Finset V) (v : V) (f : E) :
    ((incident S A v).filter fun e ↦ f ∈ hits S A ((A e).erase v)) =
      if f ∈ S then ((A f).erase v).biUnion (fun w ↦ incident S A v ∩ incident S A w) else ∅ := by
  ext e
  simp only [Finset.mem_filter, mem_incident, mem_hits, Finset.mem_erase,
    ]
  split_ifs <;> simp_all ; aesop

/-- Codegrees control the influence of each edge-bit on a residual degree. -/
lemma residual_degree_variance (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} {D C p : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card ≤ r)
    (hdeg : ∀ v ∈ U, ((incident S A v).card : ℝ) ≤ D)
    (hcodeg : ∀ v ∈ U, ∀ w ∈ U, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C)
    (v : V) (hv : v ∈ U) :
    let Y : (E → Bool) → ℝ := fun s ↦
      ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s
    expectation p (fun s ↦ (Y s - expectation p Y)^2) ≤ p * (r : ℝ)^2 * D^2 * C := by
  classical
  let T := fun e ↦ hits S A ((A e).erase v)
  have hL : ∀ e ∈ incident S A v, ((T e).card : ℝ) ≤ r * D := by
    intro e he
    obtain ⟨heS, hve⟩ := mem_incident S A v e |>.mp he
    apply (hits_card_upper S A ((A e).erase v) (fun w hw ↦
      hdeg w (hsub e heS (Finset.mem_of_mem_erase hw)))).trans
    apply mul_le_mul_of_nonneg_right _ hD
    exact_mod_cast (Finset.card_erase_le.trans (hr e heS))
  have hK : ∀ f, (((incident S A v).filter fun e ↦ f ∈ T e).card : ℝ) ≤ r * C := by
    intro f
    dsimp [T]
    rw [residual_test_frequency]
    split_ifs with hf
    · apply (card_biUnion_upper ((A f).erase v) (fun w ↦ incident S A v ∩ incident S A w)
        (fun w hw ↦ hcodeg v hv w (hsub f hf (Finset.mem_of_mem_erase hw))
          (Ne.symm (Finset.mem_erase.mp hw).1))).trans
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast (Finset.card_erase_le.trans (hr f hf))
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hb := noHit_sum_variance hp hp1 (incident S A v) T (by positivity : 0 ≤ (r : ℝ)*C) hL hK
  apply hb.trans
  have hd := hdeg v hv
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ p * (r : ℝ)^2 * D * C by positivity)
  nlinarith

/-- Count the vertices missed by the selected edges. -/
def untouched (U : Finset V) (S : Finset E) (A : E → Finset V) (s : E → Bool) : Finset V :=
  U.filter fun v ↦ ∀ e ∈ incident S A v, s e = false

lemma untouched_card (U : Finset V) (S : Finset E) (A : E → Finset V) (s : E → Bool) :
    ((untouched U S A s).card : ℝ) = ∑ v ∈ U, noHit (incident S A v) s := by
  simp only [untouched, Finset.card_eq_sum_ones, Finset.sum_filter, noHit_eq,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma untouched_variance (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} {D p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : ∀ e ∈ S, (A e).card ≤ r)
    (hdeg : ∀ v ∈ U, ((incident S A v).card : ℝ) ≤ D) :
    let Y : (E → Bool) → ℝ := fun s ↦ ((untouched U S A s).card : ℝ)
    expectation p (fun s ↦ (Y s - expectation p Y)^2) ≤ p * U.card * D * r := by
  dsimp only
  simp_rw [untouched_card]
  apply noHit_sum_variance hp hp1 U (incident S A) (Nat.cast_nonneg r) hdeg
  intro e
  by_cases he : e ∈ S
  · have hsub : (U.filter fun v ↦ e ∈ incident S A v) ⊆ A e := by
      intro v hv
      exact (mem_incident S A v e |>.mp (Finset.mem_filter.mp hv).2).2
    exact_mod_cast (Finset.card_le_card hsub).trans (hr e he)
  · have hz : (U.filter fun v ↦ e ∈ incident S A v) = ∅ := by
      ext v
      simp [he]
    rw [hz]
    simp

lemma untouched_mean_upper (U : Finset V) (S : Finset E) (A : E → Finset V)
    {D Emax p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hE : 0 ≤ Emax)
    (hdeg : ∀ v ∈ U, D ≤ ((incident S A v).card : ℝ) ∧
      ((incident S A v).card : ℝ) ≤ Emax) :
    expectation p (fun s ↦ ((untouched U S A s).card : ℝ)) ≤
      U.card * (1 - p * D + (p * Emax)^2 / 2) := by
  simp_rw [untouched_card]
  rw [expectation_sum]
  calc
    _ ≤ ∑ _v ∈ U, (1 - p * D + (p * Emax)^2 / 2) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [expectation_noHit]
      have hb := pow_bonferroni hp hp1 (incident S A v).card
      have hd := mul_le_mul_of_nonneg_left (hdeg v hv).1 hp
      have hu := mul_le_mul_of_nonneg_left (hdeg v hv).2 hp
      have hs : (p * ((incident S A v).card : ℝ))^2 ≤ (p*Emax)^2 :=
        (sq_le_sq₀ (by positivity) (mul_nonneg hp hE)).mpr hu
      nlinarith
    _ = _ := by simp; ring

lemma residual_degree_mean (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} (hr0 : 1 ≤ r) {D ε C p : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card = r)
    (hdeg : ∀ v ∈ U, |((incident S A v).card : ℝ) - D| ≤ ε)
    (hcodeg : ∀ v ∈ U, ∀ w ∈ U, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C)
    (v : V) (_hv : v ∈ U) :
    |expectation p (fun s ↦ ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s) -
      (incident S A v).card * (1 - p * ((r-1 : ℕ) : ℝ) * D)| ≤
      (incident S A v).card * (p * ((r : ℝ)*ε + (r : ℝ)^2*C) +
        (p * ((r : ℝ)*(D+ε)))^2/2) := by
  have htcard (e : E) (heS : e ∈ incident S A v) : ((A e).erase v).card = r-1 := by
    rw [Finset.card_erase_of_mem (mem_incident S A v e |>.mp heS).2, hr e
      (mem_incident S A v e |>.mp heS).1]
  have hrle : ((r-1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
  have hcard : ∀ e ∈ incident S A v,
      |((hits S A ((A e).erase v)).card : ℝ) - ((r-1 : ℕ) : ℝ)*D| ≤
        (r : ℝ)*ε + (r : ℝ)^2*C := by
    intro e heS
    have hsube : ∀ w ∈ (A e).erase v, w ∈ U := fun w hw ↦
      hsub e (mem_incident S A v e |>.mp heS).1 (Finset.mem_of_mem_erase hw)
    have hb := hits_card_deviation S A ((A e).erase v) hC
      (fun w hw ↦ hdeg w (hsube w hw))
      (fun w hw z hz hwz ↦ hcodeg w (hsube w hw) z (hsube z hz) hwz)
    rw [htcard e heS] at hb
    apply hb.trans
    exact add_le_add (mul_le_mul_of_nonneg_right hrle he)
      (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hrle) hC)
  have hupper : ∀ e ∈ incident S A v,
      ((hits S A ((A e).erase v)).card : ℝ) ≤ (r : ℝ)*(D+ε) := by
    intro e heS
    apply (hits_card_upper S A ((A e).erase v) (D := D+ε) ?_).trans
    · rw [htcard e heS]
      exact mul_le_mul_of_nonneg_right hrle (add_nonneg hD he)
    · intro w hw
      have hh := (abs_le.mp (hdeg w (hsub e (mem_incident S A v e |>.mp heS).1
        (Finset.mem_of_mem_erase hw)))).2
      linarith
  simpa only [mul_assoc] using noHit_mean_error hp hp1
    (by positivity : 0 ≤ (r : ℝ)*(D+ε)) (incident S A v)
    (fun e ↦ hits S A ((A e).erase v)) hcard hupper

/-- Edges remaining after a vertex deletion. -/
def restrictEdges (S : Finset E) (A : E → Finset V) (W : Finset V) : Finset E :=
  S.filter fun e ↦ A e ⊆ W

omit [Fintype E] [DecidableEq E] in
lemma incident_restrict (S : Finset E) (A : E → Finset V) (W : Finset V) (v : V) :
    incident (restrictEdges S A W) A v = (incident S A v).filter fun e ↦ A e ⊆ W := by
  ext e
  simp [incident, restrictEdges, and_left_comm, and_comm]

lemma residual_degree_eq (U : Finset V) (S : Finset E) (A : E → Finset V)
    (hsub : ∀ e ∈ S, A e ⊆ U) (s : E → Bool) (v : V) (hv : v ∈ untouched U S A s) :
    ((incident (restrictEdges S A (untouched U S A s)) A v).card : ℝ) =
      ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s := by
  have hvs : ∀ e ∈ incident S A v, s e = false := (Finset.mem_filter.mp hv).2
  rw [incident_restrict]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, noHit_eq]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  apply propext
  constructor
  · intro hW f hf
    obtain ⟨hfS, w, hw, hwe⟩ := mem_hits S A ((A e).erase v) f |>.mp hf
    exact (Finset.mem_filter.mp (hW (Finset.mem_of_mem_erase hw))).2 f
      (mem_incident S A w f |>.mpr ⟨hfS, hwe⟩)
  · intro hN w hw
    apply Finset.mem_filter.mpr
    refine ⟨hsub e (mem_incident S A v e |>.mp he).1 hw, ?_⟩
    intro f hf
    by_cases hwv : w = v
    · exact hvs f (hwv ▸ hf)
    · exact hN f (mem_hits S A ((A e).erase v) f |>.mpr
        ⟨(mem_incident S A w f |>.mp hf).1, w, Finset.mem_erase.mpr ⟨hwv, hw⟩,
          (mem_incident S A w f |>.mp hf).2⟩)

omit [Fintype E] in
lemma degree_loss_deleting (U B : Finset V) (S : Finset E) (A : E → Finset V)
    {C : ℝ} (_hC : 0 ≤ C) (hsub : ∀ e ∈ S, A e ⊆ U)
    (v : V) (hc : ∀ w ∈ B, v ≠ w → ((incident S A v ∩ incident S A w).card : ℝ) ≤ C)
    (hv : v ∉ B) :
    ((incident S A v).card : ℝ) - B.card*C ≤
      ((incident (restrictEdges S A (U \ B)) A v).card : ℝ) := by
  classical
  have hd : incident S A v \ incident (restrictEdges S A (U \ B)) A v ⊆
      B.biUnion (fun w ↦ incident S A v ∩ incident S A w) := by
    intro e he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    have hin := mem_incident S A v e |>.mp he
    have hnon : ¬ A e ⊆ U \ B := by
      intro h
      apply hn
      rw [incident_restrict]
      exact Finset.mem_filter.mpr ⟨he, h⟩
    obtain ⟨w, hw, hwB⟩ := Finset.not_subset.mp hnon
    have hwB' : w ∈ B := by simpa [Finset.mem_sdiff, hsub e hin.1 hw] using hwB
    exact Finset.mem_biUnion.mpr ⟨w, hwB', Finset.mem_inter.mpr
      ⟨he, mem_incident S A w e |>.mpr ⟨hin.1, hw⟩⟩⟩
  have hb := (show (((incident S A v \ incident (restrictEdges S A (U \ B)) A v).card) : ℝ) ≤
      (B.biUnion (fun w ↦ incident S A v ∩ incident S A w)).card from
        Nat.cast_le.mpr (Finset.card_le_card hd)).trans
    (card_biUnion_upper B _ (fun w hw ↦ hc w hw (fun h ↦ hv (h ▸ hw))))
  have hcard := Finset.card_le_card_sdiff_add_card (s := incident S A v)
    (t := incident (restrictEdges S A (U \ B)) A v)
  have hcard' : ((incident S A v).card : ℝ) ≤
    (incident S A v \ incident (restrictEdges S A (U \ B)) A v).card +
      (incident (restrictEdges S A (U \ B)) A v).card := by exact_mod_cast hcard
  linarith

/-- The selected edges that meet no other selected edge. -/
def isolated (S : Finset E) (A : E → Finset V) (s : E → Bool) : Finset E :=
  S.filter fun e ↦ s e = true ∧ ∀ f ∈ S, f ≠ e → s f = true → Disjoint (A e) (A f)

def colliding (S : Finset E) (A : E → Finset V) (s : E → Bool) : Finset E :=
  S.filter fun e ↦ s e = true ∧ ∃ f ∈ S, f ≠ e ∧ s f = true ∧ ¬ Disjoint (A e) (A f)

def collisionCount (U : Finset V) (S : Finset E) (A : E → Finset V) (s : E → Bool) : ℝ :=
  ∑ v ∈ U, ∑ e ∈ incident S A v, ∑ f ∈ (incident S A v).erase e,
    selectedIndicator e s * selectedIndicator f s

omit [Fintype E] in
lemma collisionCount_nonneg (U : Finset V) (S : Finset E) (A : E → Finset V) (s : E → Bool) :
    0 ≤ collisionCount U S A s := by
  apply Finset.sum_nonneg
  intro v hv
  apply Finset.sum_nonneg
  intro e he
  apply Finset.sum_nonneg
  intro f hf
  exact mul_nonneg (selectedIndicator_nonneg e s) (selectedIndicator_nonneg f s)

lemma collisionCount_mean (U : Finset V) (S : Finset E) (A : E → Finset V)
    {p D : ℝ} (hD : 0 ≤ D) (hdeg : ∀ v ∈ U, ((incident S A v).card : ℝ) ≤ D) :
    expectation p (collisionCount U S A) ≤ p^2 * U.card * D^2 := by
  change expectation p (fun s ↦ ∑ v ∈ U, ∑ e ∈ incident S A v,
    ∑ f ∈ (incident S A v).erase e, selectedIndicator e s * selectedIndicator f s) ≤ _
  simp_rw [expectation_sum]
  calc
    _ ≤ ∑ v ∈ U, (p^2 * D^2) := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        _ = ∑ e ∈ incident S A v, ∑ f ∈ (incident S A v).erase e, p^2 := by
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro f hf
          exact expectation_selected_mul p e f (Ne.symm (Finset.mem_erase.mp hf).1)
        _ ≤ ∑ e ∈ incident S A v, (incident S A v).card * p^2 := by
          apply Finset.sum_le_sum
          intro e he
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (sq_nonneg p)
        _ = p^2 * ((incident S A v).card : ℝ)^2 := by simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (Nat.cast_nonneg _) hD).mpr (hdeg v hv)) (sq_nonneg p)
    _ = _ := by simp; ring

omit [Fintype E] in
lemma colliding_card_le (U : Finset V) (S : Finset E) (A : E → Finset V)
    (hsub : ∀ e ∈ S, A e ⊆ U) (s : E → Bool) :
    ((colliding S A s).card : ℝ) ≤ collisionCount U S A s := by
  classical
  let T : E → V → ℝ := fun e v ↦ if v ∈ A e then
    ∑ f ∈ (incident S A v).erase e, selectedIndicator e s * selectedIndicator f s else 0
  have hT : ∀ e v, 0 ≤ T e v := by
    intro e v
    dsimp [T]
    split_ifs
    · exact Finset.sum_nonneg fun f _ ↦
        mul_nonneg (selectedIndicator_nonneg e s) (selectedIndicator_nonneg f s)
    · rfl
  have hid : collisionCount U S A s = ∑ e ∈ S, ∑ v ∈ U, T e v := by
    dsimp [collisionCount, T, incident]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hid]
  simp only [colliding, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro e he
  split_ifs with h
  · obtain ⟨hs, f, hf, hfe, hfs, hinter⟩ := h
    obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hinter
    have hvU := hsub e he hve
    have hfinc : f ∈ (incident S A v).erase e :=
      Finset.mem_erase.mpr ⟨hfe, mem_incident S A v f |>.mpr ⟨hf, hvf⟩⟩
    have hb : (1 : ℝ) ≤ T e v := by
      dsimp [T]
      rw [ite_eq_left hve]
      have hh := Finset.single_le_sum (fun g hg ↦
        mul_nonneg (selectedIndicator_nonneg e s) (selectedIndicator_nonneg g s)) hfinc
      simpa [selectedIndicator, hs, hfs] using hh
    exact hb.trans (Finset.single_le_sum (fun w _ ↦ hT e w) hvU)
  · exact Finset.sum_nonneg fun v hv ↦ hT e v

lemma isolated_pairwise (S : Finset E) (A : E → Finset V) (s : E → Bool) :
    (isolated S A s : Set E).Pairwise (fun e f ↦ Disjoint (A e) (A f)) := by
  intro e he f hf hef
  have hE := Finset.mem_filter.mp he
  have hF := Finset.mem_filter.mp hf
  exact hE.2.2 f hF.1 hef.symm hF.2.1

lemma isolated_untouched_disjoint (U : Finset V) (S : Finset E) (A : E → Finset V)
    (s : E → Bool) : Disjoint ((isolated S A s).biUnion A) (untouched U S A s) := by
  apply Finset.disjoint_left.mpr
  intro v hv hvW
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  have heS := (Finset.mem_filter.mp he).1
  have hsel := (Finset.mem_filter.mp he).2.1
  have hno := (Finset.mem_filter.mp hvW).2 e (mem_incident S A v e |>.mpr ⟨heS, hve⟩)
  simp_all

lemma wasted_vertices_le (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card ≤ r)
    (s : E → Bool) :
    ((U \ (untouched U S A s ∪ (isolated S A s).biUnion A)).card : ℝ) ≤
      r * collisionCount U S A s := by
  classical
  have hsubset : U \ (untouched U S A s ∪ (isolated S A s).biUnion A) ⊆
      (colliding S A s).biUnion A := by
    intro v hv
    obtain ⟨hvU, hvnot⟩ := Finset.mem_sdiff.mp hv
    have hnot : ¬ ∀ e ∈ incident S A v, s e = false := by
      intro hh
      exact hvnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, hh⟩))
    push Not at hnot
    obtain ⟨e, he, hse⟩ := hnot
    have hse' : s e = true := by cases hs : s e <;> simp_all
    have heS := (mem_incident S A v e |>.mp he).1
    have hve := (mem_incident S A v e |>.mp he).2
    have hnotiso : e ∉ isolated S A s := by
      intro hh
      exact hvnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hh, hve⟩))
    have hcounter : ¬ ∀ f ∈ S, f ≠ e → s f = true → Disjoint (A e) (A f) := by
      intro hh
      exact hnotiso (Finset.mem_filter.mpr ⟨heS, hse', hh⟩)
    push Not at hcounter
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hse', hcounter⟩, hve⟩
  calc
    _ ≤ (((colliding S A s).biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
    _ ≤ (colliding S A s).card * (r : ℝ) := card_biUnion_upper _ _ fun e he ↦
      Nat.cast_le.mpr (hr e (Finset.mem_filter.mp he).1)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (colliding_card_le U S A hsub s) (Nat.cast_nonneg r)
      simpa only [mul_comm] using hh

lemma nibble_budget_inequalities {n r D C a K : ℝ}
    (hn : 0 < n) (_hr : 0 ≤ r) (hD : 0 < D) (_hC : 0 ≤ C)
    (ha : 0 < a) (hK : 0 ≤ K) (hcode : n*C ≤ K*D)
    (hsize : 512*r ≤ a*n) (hmany : 16*r^2*(K+1)^2 ≤ a^5*n) :
    4*n*(4*a*r^2*D*C) ≤ (a^2*D)^2 * (a^2*n/(K+1)) ∧
    4*(2*a*n*r) ≤ (a*n/8)^2 := by
  have hK1 : 0 < K+1 := by linarith
  have hh : 16*r^2*K*(K+1) ≤ a^5*n := by
    calc
      _ ≤ 16*r^2*(K+1)*(K+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : K ≤ K+1)
          (by positivity : 0 ≤ 16*r^2)) hK1.le
      _ = 16*r^2*(K+1)^2 := by ring
      _ ≤ _ := hmany
  have hdiv : 16*r^2*K ≤ a^5*n/(K+1) := (le_div_iff₀ hK1).mpr hh
  constructor
  · calc
      _ = (16*a*r^2*D)*(n*C) := by ring
      _ ≤ (16*a*r^2*D)*(K*D) := mul_le_mul_of_nonneg_left hcode (by positivity)
      _ = (a*D^2)*(16*r^2*K) := by ring
      _ ≤ (a*D^2)*(a^5*n/(K+1)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by ring
  · have hh := mul_le_mul_of_nonneg_left hsize (show 0 ≤ a*n by positivity)
    nlinarith only [hh]

lemma nibble_bad_loss {n D C a K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hcode : n*C ≤ K*D) :
    (a^2*n/(K+1))*C ≤ a^2*D := by
  have hK1 : 0 < K+1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
  have hh := mul_le_mul_of_nonneg_left hcode (sq_nonneg a)
  nlinarith only [hh, mul_nonneg (sq_nonneg a) hD]

lemma residual_mean_estimate (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} (hr0 : 1 ≤ r) {D ε C p a : ℝ}
    (hD : 0 < D) (he : 0 ≤ ε) (heD : ε ≤ D) (hC : 0 ≤ C) (hCa : C ≤ a*D)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hpa : p*D = a)
    (hra : (r : ℝ)*a ≤ 1)
    (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card = r)
    (hdeg : ∀ v ∈ U, |((incident S A v).card : ℝ) - D| ≤ ε)
    (hcodeg : ∀ v ∈ U, ∀ w ∈ U, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C)
    (v : V) (hv : v ∈ U) :
    |expectation p (fun s ↦ ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s) -
      (1 - ((r-1 : ℕ) : ℝ)*a)*D| ≤ (1+2*(r : ℝ)*a)*ε + 6*(r : ℝ)^2*a^2*D := by
  let d : ℝ := (incident S A v).card
  let q : ℝ := 1 - ((r-1 : ℕ) : ℝ)*a
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hd : d ≤ 2*D := by have := (abs_le.mp (hdeg v hv)).2; dsimp [d]; linarith
  have hq1 : q ≤ 1 := by
    dsimp [q]
    linarith [mul_nonneg (Nat.cast_nonneg (r-1)) ha]
  have hq0 : 0 ≤ q := by
    have hrl : ((r-1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have hh := mul_le_mul_of_nonneg_right hrl ha
    dsimp [q]
    linarith
  have hmean := residual_degree_mean U S A hr0 hD.le he hC hp hp1 hsub hr hdeg hcodeg v hv
  have hqeq : 1 - p*((r-1 : ℕ) : ℝ)*D = q := by dsimp [q]; nlinarith only [hpa]
  rw [hqeq] at hmean
  have hglobal : p * ((r : ℝ)*(D+ε)) ≤ 2*a*r := by
    calc
      _ ≤ p*((r : ℝ)*(2*D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith : D+ε ≤ 2*D) (Nat.cast_nonneg _)) hp
      _ = _ := by nlinarith only [hpa]
  have hsq : (p*((r : ℝ)*(D+ε)))^2/2 ≤ 2*a^2*(r : ℝ)^2 := by
    have hh := (sq_le_sq₀ (show 0 ≤ p*((r : ℝ)*(D+ε)) by positivity)
      (show 0 ≤ 2*a*r by positivity)).mpr hglobal
    nlinarith only [hh]
  have hC' : p*(r : ℝ)^2*C ≤ a^2*(r : ℝ)^2 := by
    calc
      _ ≤ p*(r : ℝ)^2*(a*D) := mul_le_mul_of_nonneg_left hCa (by positivity)
      _ = _ := by linear_combination a * (r : ℝ)^2 * hpa
  have hinner : p*((r : ℝ)*ε+(r : ℝ)^2*C)+(p*((r : ℝ)*(D+ε)))^2/2 ≤
      p*(r : ℝ)*ε+3*a^2*(r : ℝ)^2 := by nlinarith only [hC', hsq]
  have hbound : d * (p*((r : ℝ)*ε+(r : ℝ)^2*C)+(p*((r : ℝ)*(D+ε)))^2/2) ≤
      2*(r : ℝ)*a*ε+6*(r : ℝ)^2*a^2*D := by
    calc
      _ ≤ d*(p*(r : ℝ)*ε+3*a^2*(r : ℝ)^2) := mul_le_mul_of_nonneg_left hinner hd0
      _ ≤ (2*D)*(p*(r : ℝ)*ε+3*a^2*(r : ℝ)^2) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by linear_combination 2 * (r : ℝ) * ε * hpa
  have hcenter : |d*q-q*D| ≤ ε := by
    have hh : |d*q-q*D| = |d-D| * q := by
      rw [show d*q-q*D = (d-D)*q by ring, abs_mul, abs_of_nonneg hq0]
    rw [hh]
    exact (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)).trans (by simpa [d] using hdeg v hv)
  calc
    _ ≤ |expectation p (fun s ↦ ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s) - d*q| +
        |d*q-q*D| := abs_sub_le _ _ _
    _ ≤ (2*(r : ℝ)*a*ε+6*(r : ℝ)^2*a^2*D)+ε := add_le_add (hmean.trans hbound) hcenter
    _ = _ := by ring

omit [Fintype E] [DecidableEq E] in
lemma incident_restrict_subset (S : Finset E) (A : E → Finset V) (W : Finset V) (v : V) :
    incident (restrictEdges S A W) A v ⊆ incident S A v := by
  rw [incident_restrict]
  exact Finset.filter_subset _ _

lemma one_round (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} (hr0 : 1 ≤ r) {D ε C a K : ℝ}
    (hD : 1 ≤ D) (he : 0 ≤ ε) (hequarter : ε ≤ D/4) (hC : 0 ≤ C)
    (ha : 0 < a) (ha16 : a ≤ 1/16) (hra : (r : ℝ)*a ≤ 1/4)
    (hK : 0 ≤ K) (hcode : U.card*C ≤ K*D) (hCa : C ≤ a*D)
    (hsize : 512*(r : ℝ) ≤ a*U.card)
    (hmany : 16*(r : ℝ)^2*(K+1)^2 ≤ a^5*U.card)
    (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card = r)
    (hdeg : ∀ v ∈ U, |((incident S A v).card : ℝ) - D| ≤ ε)
    (hcodeg : ∀ v ∈ U, ∀ w ∈ U, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C) :
    ∃ W : Finset V, ∃ T M : Finset E,
      W ⊆ U ∧ T ⊆ S ∧ (∀ e ∈ T, A e ⊆ W) ∧ M ⊆ S ∧
      (M : Set E).Pairwise (fun e f ↦ Disjoint (A e) (A f)) ∧
      Disjoint W (M.biUnion A) ∧
      ((W.card : ℝ) ≤ (1-a/2)*U.card) ∧
      (((U \ (W ∪ M.biUnion A)).card : ℝ) ≤ (16*(r : ℝ)+1)*a^2*U.card) ∧
      ∀ v ∈ W, |((incident T A v).card : ℝ) - (1-((r-1 : ℕ) : ℝ)*a)*D| ≤
        (1+2*(r : ℝ)*a)*ε + 8*(r : ℝ)^2*a^2*D := by
  classical
  let n : ℝ := U.card
  let p : ℝ := a/D
  let Y : V → (E → Bool) → ℝ := fun v s ↦
    ∑ e ∈ incident S A v, noHit (hits S A ((A e).erase v)) s
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hD0 : 0 < D := by linarith
  have heD : ε ≤ D := by linarith
  have hn : 0 < n := by dsimp [n]; nlinarith only [hsize, hr1, ha]
  have hn0 : 0 ≤ n := hn.le
  have hp : 0 ≤ p := div_nonneg ha.le hD0.le
  have hp1 : p ≤ 1 := (div_le_one hD0).mpr (by linarith)
  have hpa : p*D = a := div_mul_cancel₀ a hD0.ne'
  have hK1 : 0 < K+1 := by linarith
  have hmax : ∀ v ∈ U, ((incident S A v).card : ℝ) ≤ D+ε := by
    intro v hv
    have := (abs_le.mp (hdeg v hv)).2
    linarith
  have hmult : p*(D+ε) ≤ 2*a := by
    have hh := mul_le_mul_of_nonneg_left heD hp
    nlinarith only [hh, hpa]
  have hmul0 : 0 ≤ p*(D+ε) := by positivity
  have hsq : (p*(D+ε))^2 ≤ 4*a^2 := by
    have hh := (sq_le_sq₀ hmul0 (by positivity : 0 ≤ 2*a)).mpr hmult
    nlinarith only [hh]
  have hY : ∀ v ∈ U, expectation p (fun s ↦ (Y v s - expectation p (Y v))^2) ≤
      4*a*(r : ℝ)^2*D*C := by
    intro v hv
    have hh := residual_degree_variance U S A (by linarith : 0 ≤ D+ε) hC hp hp1 hsub
      (fun e he ↦ (hr e he).le) hmax hcodeg v hv
    apply hh.trans
    have hsq' : (D+ε)^2 ≤ (2*D)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ = (p*(r : ℝ)^2*C)*(D+ε)^2 := by ring
      _ ≤ (p*(r : ℝ)^2*C)*(2*D)^2 := mul_le_mul_of_nonneg_left hsq' (by positivity)
      _ = _ := by linear_combination 4*(r : ℝ)^2*D*C*hpa
  have hZ : expectation p (fun s ↦ (((untouched U S A s).card : ℝ) -
      expectation p (fun s ↦ ((untouched U S A s).card : ℝ)))^2) ≤ 2*a*n*r := by
    apply (untouched_variance U S A hp hp1 (fun e he ↦ (hr e he).le) hmax).trans
    calc
      _ ≤ p*n*(2*D)*r := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : D+ε ≤ 2*D)
          (by positivity : 0 ≤ p*n)) (Nat.cast_nonneg r)
      _ = _ := by linear_combination 2*n*(r : ℝ)*hpa
  have hCollision : expectation p (collisionCount U S A) ≤ 4*a^2*n := by
    apply (collisionCount_mean U S A (by linarith : 0 ≤ D+ε) hmax).trans
    have hh := mul_le_mul_of_nonneg_left hsq hn0
    nlinarith only [hh]
  have hbudgets := nibble_budget_inequalities hn (Nat.cast_nonneg r) hD0 hC ha hK hcode hsize hmany
  obtain ⟨s, hsB, hsZ, hsC⟩ := exists_controlled_outcome hp hp1 U Y
    (fun s ↦ ((untouched U S A s).card : ℝ)) (collisionCount U S A)
    (t := a^2*D) (b := a^2*n/(K+1)) (u := a*n/8) (c := 16*a^2*n)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hY hZ (collisionCount_nonneg U S A) hCollision hbudgets.1 hbudgets.2 (by ring_nf; rfl)
  let B : Finset V := U.filter fun v ↦ a^2*D < |Y v s - expectation p (Y v)|
  let U₀ := untouched U S A s
  let W := U₀ \ B
  let S₀ := restrictEdges S A U₀
  let T := restrictEdges S₀ A W
  let M := isolated S A s
  have hU₀ : U₀ ⊆ U := Finset.filter_subset _ _
  have hW₀ : W ⊆ U₀ := Finset.sdiff_subset
  have hS₀ : S₀ ⊆ S := Finset.filter_subset _ _
  have hT₀ : T ⊆ S₀ := Finset.filter_subset _ _
  have hsub₀ : ∀ e ∈ S₀, A e ⊆ U₀ := fun e he ↦ (Finset.mem_filter.mp he).2
  have hTW : ∀ e ∈ T, A e ⊆ W := fun e he ↦ (Finset.mem_filter.mp he).2
  have hMS : M ⊆ S := Finset.filter_subset _ _
  have hBcard : (B.card : ℝ) ≤ a^2*n/(K+1) := hsB
  have hbmax : a^2*n/(K+1) ≤ a^2*n := by
    rw [div_le_iff₀ hK1]
    nlinarith only [mul_nonneg (show 0 ≤ a^2*n by positivity) hK]
  have hmeanZ : expectation p (fun s ↦ ((untouched U S A s).card : ℝ)) ≤ n*(1-5*a/8) := by
    apply (untouched_mean_upper U S A hp hp1 (by linarith : 0 ≤ D+ε) (D := D-ε) ?_).trans
    · apply mul_le_mul_of_nonneg_left _ hn0
      have hpe : p*ε ≤ a/4 := by
        have hh := mul_le_mul_of_nonneg_left hequarter hp
        nlinarith only [hh, hpa]
      have haa := mul_nonneg ha.le (sub_nonneg.mpr ha16)
      nlinarith only [hpe, hpa, hsq, haa]
    · intro v hv
      have hb := abs_le.mp (hdeg v hv)
      constructor <;> linarith
  have hUcard : (U₀.card : ℝ) ≤ (1-a/2)*n := by
    have hh := (abs_le.mp hsZ).2
    dsimp [U₀]
    linarith
  have hwaste0 : ((U \ (U₀ ∪ M.biUnion A)).card : ℝ) ≤ r*collisionCount U S A s :=
    wasted_vertices_le U S A hsub (fun e he ↦ (hr e he).le) s
  have hwaste : ((U \ (W ∪ M.biUnion A)).card : ℝ) ≤ (16*(r : ℝ)+1)*a^2*n := by
    have hset : U \ (W ∪ M.biUnion A) ⊆ (U \ (U₀ ∪ M.biUnion A)) ∪ B := by
      intro v hv
      simp only [W, Finset.mem_sdiff, Finset.mem_union] at *
      tauto
    have hcard : ((U \ (W ∪ M.biUnion A)).card : ℝ) ≤
        (U \ (U₀ ∪ M.biUnion A)).card + B.card := by
      exact_mod_cast (Finset.card_le_card hset).trans (Finset.card_union_le _ _)
    have hc := mul_le_mul_of_nonneg_left hsC (Nat.cast_nonneg r)
    nlinarith only [hcard, hwaste0, hBcard, hbmax, hc]
  refine ⟨W, T, M, hW₀.trans hU₀, hT₀.trans hS₀, hTW, hMS,
    isolated_pairwise S A s,
    (isolated_untouched_disjoint U S A s).symm.mono_left hW₀,
    (Nat.cast_le.mpr (Finset.card_le_card hW₀)).trans hUcard, hwaste, ?_⟩
  intro v hv
  obtain ⟨hv₀, hvB⟩ := Finset.mem_sdiff.mp hv
  have hvU := hU₀ hv₀
  have htest : |Y v s - expectation p (Y v)| ≤ a^2*D := by
    apply le_of_not_gt
    intro hh
    exact hvB (Finset.mem_filter.mpr ⟨hvU, hh⟩)
  have hmeanY := residual_mean_estimate U S A hr0 hD0 he heD hC hCa hp hp1 ha.le hpa
    (by linarith : (r : ℝ)*a ≤ 1) hsub hr hdeg hcodeg v hvU
  have hdegeq : ((incident S₀ A v).card : ℝ) = Y v s :=
    residual_degree_eq U S A hsub s v hv₀
  have hdegree0 : |((incident S₀ A v).card : ℝ) - (1-((r-1 : ℕ) : ℝ)*a)*D| ≤
      (1+2*(r : ℝ)*a)*ε + 6*(r : ℝ)^2*a^2*D + a^2*D := by
    rw [hdegeq]
    exact (abs_sub_le (Y v s) (expectation p (Y v)) _).trans (by linarith)
  have hc₀ : ∀ w ∈ B, v ≠ w → ((incident S₀ A v ∩ incident S₀ A w).card : ℝ) ≤ C := by
    intro w hw hvw
    apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
      (incident_restrict_subset S A U₀ v) (incident_restrict_subset S A U₀ w)))).trans
    exact hcodeg v hvU w (Finset.mem_filter.mp hw).1 hvw
  have hloss := degree_loss_deleting U₀ B S₀ A hC hsub₀ v hc₀ hvB
  change ((incident S₀ A v).card : ℝ) - B.card*C ≤ ((incident T A v).card : ℝ) at hloss
  have hBCloss : B.card*C ≤ a^2*D :=
    (mul_le_mul_of_nonneg_right hBcard hC).trans (nibble_bad_loss hD0.le hK hcode)
  have hupper : ((incident T A v).card : ℝ) ≤ (incident S₀ A v).card :=
    Nat.cast_le.mpr (Finset.card_le_card (incident_restrict_subset S₀ A W v))
  have hrerr : 2*a^2*D ≤ 2*(r : ℝ)^2*a^2*D := by
    have hh : (2 : ℝ) ≤ 2*(r : ℝ)^2 := by nlinarith only [hr1]
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ a^2*D by positivity)
    nlinarith only [hh']
  apply abs_le.mpr
  have hlow0 := (abs_le.mp hdegree0).1
  have hupp0 := (abs_le.mp hdegree0).2
  constructor <;> nlinarith only [hloss, hBCloss, hupper, hrerr, hlow0, hupp0]

omit [Fintype E] [DecidableEq E] in
lemma incident_mono {S T : Finset E} (h : S ⊆ T) (A : E → Finset V) (v : V) :
    incident S A v ⊆ incident T A v := by
  intro e he
  obtain ⟨he, hv⟩ := mem_incident S A v e |>.mp he
  exact mem_incident T A v e |>.mpr ⟨h he, hv⟩

/-- The bookkeeping invariant of a partial matching and its active graph. -/
structure PackingState (U : Finset V) (S : Finset E) (A : E → Finset V) where
  vertices : Finset V
  edges : Finset E
  chosen : Finset E
  vertices_sub : vertices ⊆ U
  edges_sub : edges ⊆ S
  support : ∀ e ∈ edges, A e ⊆ vertices
  chosen_sub : chosen ⊆ S
  matching : (chosen : Set E).Pairwise (fun e f ↦ Disjoint (A e) (A f))
  separation : Disjoint vertices (chosen.biUnion A)

namespace PackingState

noncomputable def initial (U : Finset V) (S : Finset E) (A : E → Finset V)
    (hsub : ∀ e ∈ S, A e ⊆ U) : PackingState U S A where
  vertices := U
  edges := S
  chosen := ∅
  vertices_sub := Finset.Subset.refl _
  edges_sub := Finset.Subset.refl _
  support := hsub
  chosen_sub := Finset.empty_subset _
  matching := by simp
  separation := by simp

noncomputable def compose {U : Finset V} {S : Finset E} {A : E → Finset V}
    (P : PackingState U S A) (Q : PackingState P.vertices P.edges A) : PackingState U S A where
  vertices := Q.vertices
  edges := Q.edges
  chosen := P.chosen ∪ Q.chosen
  vertices_sub := Q.vertices_sub.trans P.vertices_sub
  edges_sub := Q.edges_sub.trans P.edges_sub
  support := Q.support
  chosen_sub := Finset.union_subset P.chosen_sub (Q.chosen_sub.trans P.edges_sub)
  matching := by
    have hcross (e : E) (he : e ∈ P.chosen) (f : E) (hf : f ∈ Q.chosen) :
        Disjoint (A e) (A f) := by
      apply P.separation.symm.mono
      · intro v hv
        exact Finset.mem_biUnion.mpr ⟨e, he, hv⟩
      · exact P.support f (Q.chosen_sub hf)
    intro e he f hf hef
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact P.matching he hf hef
    · exact hcross e he f hf
    · exact (hcross f hf e he).symm
    · exact Q.matching he hf hef
  separation := by
    rw [Finset.union_biUnion]
    exact Finset.disjoint_union_right.mpr
      ⟨P.separation.mono_left Q.vertices_sub, Q.separation⟩

omit [Fintype E] in
lemma compose_waste {U : Finset V} {S : Finset E} {A : E → Finset V}
    (P : PackingState U S A) (Q : PackingState P.vertices P.edges A) :
    ((U \ ((P.compose Q).vertices ∪ (P.compose Q).chosen.biUnion A)).card : ℝ) ≤
      (U \ (P.vertices ∪ P.chosen.biUnion A)).card +
      (P.vertices \ (Q.vertices ∪ Q.chosen.biUnion A)).card := by
  have hsub : U \ ((P.compose Q).vertices ∪ (P.compose Q).chosen.biUnion A) ⊆
      (U \ (P.vertices ∪ P.chosen.biUnion A)) ∪
      (P.vertices \ (Q.vertices ∪ Q.chosen.biUnion A)) := by
    intro v hv
    simp only [compose, Finset.union_biUnion, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end PackingState

/-- Iteration with stopping when the requested small residual has already
been reached. All choices are finite and use the one-round theorem. -/
lemma nibble_iteration (U : Finset V) (S : Finset E) (A : E → Finset V)
    {r : ℕ} (hr0 : 1 ≤ r) (k : ℕ) {D ε C a K d : ℝ}
    (hD : 0 < D) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (ha : 0 < a) (ha16 : a ≤ 1/16) (hra : (r : ℝ)*a ≤ 1/4)
    (hK : 0 ≤ K) (_hd : 0 < d)
    (hDmin : 1 ≤ (1-((r-1 : ℕ) : ℝ)*a)^k*D)
    (hecap : (1+2*(r : ℝ)*a)^k*(ε+8*(r : ℝ)^2*a^2*D*k) ≤
      (1-((r-1 : ℕ) : ℝ)*a)^k*D/4)
    (hCmin : C ≤ a*((1-((r-1 : ℕ) : ℝ)*a)^k*D))
    (hcode : U.card*C ≤ K*((1-((r-1 : ℕ) : ℝ)*a)^k*D))
    (hsize : 512*(r : ℝ) ≤ a*d*U.card)
    (hmany : 16*(r : ℝ)^2*(K+1)^2 ≤ a^5*d*U.card)
    (hcontract : (1-a/2)^k ≤ d)
    (hsub : ∀ e ∈ S, A e ⊆ U) (hr : ∀ e ∈ S, (A e).card = r)
    (hdeg : ∀ v ∈ U, |((incident S A v).card : ℝ) - D| ≤ ε)
    (hcodeg : ∀ v ∈ U, ∀ w ∈ U, v ≠ w →
      ((incident S A v ∩ incident S A w).card : ℝ) ≤ C) :
    ∃ P : PackingState U S A,
      ((P.vertices.card : ℝ) ≤ d*U.card) ∧
      (((U \ (P.vertices ∪ P.chosen.biUnion A)).card : ℝ) ≤
        k*(16*(r : ℝ)+1)*a^2*U.card) := by
  classical
  let q : ℝ := 1-((r-1 : ℕ) : ℝ)*a
  let g : ℝ := 1+2*(r : ℝ)*a
  let b : ℝ := 1-a/2
  let er : ℕ → ℝ := fun i ↦ g^i*(ε+8*(r : ℝ)^2*a^2*D*i)
  let c : ℝ := (16*(r : ℝ)+1)*a^2
  have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrle : ((r-1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
  have hq0 : 0 ≤ q := by
    have hh := mul_le_mul_of_nonneg_right hrle ha.le
    dsimp [q]
    linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [mul_nonneg (Nat.cast_nonneg (r-1)) ha.le]
  have hg : 1 ≤ g := by dsimp [g]; nlinarith only [mul_nonneg hr0' ha.le]
  have hg0 : 0 ≤ g := by linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hDibounds (i : ℕ) (hi : i ≤ k) : q^k*D ≤ q^i*D ∧ q^i*D ≤ D := by
    constructor
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hi) hD.le
    · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hD.le).trans_eq (one_mul D)
  have hernonneg (i : ℕ) : 0 ≤ er i := by dsimp [er]; positivity
  have herbounds (i : ℕ) (hi : i ≤ k) : er i ≤ q^i*D/4 := by
    have herle : er i ≤ er k := by
      apply mul_le_mul
      · exact pow_le_pow_right₀ hg hi
      · have hh : (i : ℝ) ≤ k := by exact_mod_cast hi
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh
          (show 0 ≤ 8*(r : ℝ)^2*a^2*D by positivity))
      · positivity
      · positivity
    exact (herle.trans hecap).trans (div_le_div_of_nonneg_right (hDibounds i hi).1 (by norm_num))
  have herrec (i : ℕ) : g*er i+8*(r : ℝ)^2*a^2*(q^i*D) ≤ er (i+1) := by
    have hiD : q^i*D ≤ D :=
      (mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hD.le).trans_eq (one_mul D)
    have hgpow : 1 ≤ g^(i+1) := one_le_pow₀ hg
    have hcD : 0 ≤ 8*(r : ℝ)^2*a^2*D := by positivity
    have hh : 8*(r : ℝ)^2*a^2*(q^i*D) ≤ g^(i+1)*(8*(r : ℝ)^2*a^2*D) := by
      calc
        _ ≤ 8*(r : ℝ)^2*a^2*D := mul_le_mul_of_nonneg_left hiD (by positivity)
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hgpow hcD
    have heq : er (i+1) = g*er i + g^(i+1)*(8*(r : ℝ)^2*a^2*D) := by
      dsimp [er]
      rw [pow_succ]
      push_cast
      ring
    rw [heq]
    exact add_le_add le_rfl hh
  have hiter : ∀ i ≤ k, ∃ P : PackingState U S A,
      (((P.vertices.card : ℝ) ≤ d*U.card) ∨
        ((P.vertices.card : ℝ) ≤ b^i*U.card) ∧
        ∀ v ∈ P.vertices, |((incident P.edges A v).card : ℝ)-q^i*D| ≤ er i) ∧
      (((U \ (P.vertices ∪ P.chosen.biUnion A)).card : ℝ) ≤ i*c*U.card) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨PackingState.initial U S A hsub, Or.inr ⟨?_, ?_⟩, ?_⟩
      · simp [PackingState.initial]
      · simpa [PackingState.initial, er] using hdeg
      · simp [PackingState.initial]
    | succ i ih =>
      intro hik
      have hik' : i ≤ k := (Nat.le_succ i).trans hik
      obtain ⟨P, hP, hwasteP⟩ := ih hik'
      rcases hP with hsmall | ⟨hcount, hregular⟩
      · refine ⟨P, Or.inl hsmall, hwasteP.trans ?_⟩
        have hh : (i : ℝ) ≤ (i+1 : ℕ) := by exact_mod_cast Nat.le_succ i
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc0) (Nat.cast_nonneg U.card)
      · by_cases hsmall : (P.vertices.card : ℝ) ≤ d*U.card
        · refine ⟨P, Or.inl hsmall, hwasteP.trans ?_⟩
          have hh : (i : ℝ) ≤ (i+1 : ℕ) := by exact_mod_cast Nat.le_succ i
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc0) (Nat.cast_nonneg U.card)
        have hlarge : d*U.card < (P.vertices.card : ℝ) := lt_of_not_ge hsmall
        have hni : (P.vertices.card : ℝ) ≤ U.card := Nat.cast_le.mpr (Finset.card_le_card P.vertices_sub)
        have hDi : 1 ≤ q^i*D := hDmin.trans (hDibounds i hik').1
        have hcodei : P.vertices.card*C ≤ K*(q^i*D) :=
          (mul_le_mul_of_nonneg_right hni hC).trans
            (hcode.trans (mul_le_mul_of_nonneg_left (hDibounds i hik').1 hK))
        have hsizei : 512*(r : ℝ) ≤ a*P.vertices.card := by
          have hh := mul_le_mul_of_nonneg_left hlarge.le ha.le
          nlinarith only [hsize, hh]
        have hmanyi : 16*(r : ℝ)^2*(K+1)^2 ≤ a^5*P.vertices.card := by
          have hh := mul_le_mul_of_nonneg_left hlarge.le (show 0 ≤ a^5 by positivity)
          nlinarith only [hmany, hh]
        have hcodegi : ∀ v ∈ P.vertices, ∀ w ∈ P.vertices, v ≠ w →
            ((incident P.edges A v ∩ incident P.edges A w).card : ℝ) ≤ C := by
          intro v hv w hw hvw
          apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
            (incident_mono P.edges_sub A v) (incident_mono P.edges_sub A w)))).trans
          exact hcodeg v (P.vertices_sub hv) w (P.vertices_sub hw) hvw
        obtain ⟨W, T, M, hWU, hTS, hTW, hMS, hmatch, hsep, hWcard, hwaste, hreg⟩ :=
          one_round P.vertices P.edges A hr0 hDi (hernonneg i) (herbounds i hik') hC
            ha ha16 hra hK hcodei
            (hCmin.trans (mul_le_mul_of_nonneg_left (hDibounds i hik').1 ha.le))
            hsizei hmanyi P.support (fun e he ↦ hr e (P.edges_sub he)) hregular hcodegi
        let Q : PackingState P.vertices P.edges A := ⟨W,T,M,hWU,hTS,hTW,hMS,hmatch,hsep⟩
        refine ⟨P.compose Q, Or.inr ⟨?_, ?_⟩, ?_⟩
        · change (W.card : ℝ) ≤ b^(i+1)*U.card
          calc
            _ ≤ b*P.vertices.card := hWcard
            _ ≤ b*(b^i*U.card) := mul_le_mul_of_nonneg_left hcount hb0
            _ = _ := by rw [pow_succ]; ring
        · intro v hv
          change |((incident T A v).card : ℝ)-q^(i+1)*D| ≤ er (i+1)
          have hh := hreg v hv
          have heq : (1-((r-1 : ℕ) : ℝ)*a)*(q^i*D) = q^(i+1)*D := by
            change q*(q^i*D) = _
            rw [pow_succ]
            ring
          rw [heq] at hh
          exact hh.trans (herrec i)
        · apply (PackingState.compose_waste P Q).trans
          change (U \ (P.vertices ∪ P.chosen.biUnion A)).card +
            ((P.vertices \ (W ∪ M.biUnion A)).card : ℝ) ≤ (i+1 : ℕ)*c*U.card
          have hh := mul_le_mul_of_nonneg_left hni hc0
          change ((P.vertices \ (W ∪ M.biUnion A)).card : ℝ) ≤ c*P.vertices.card at hwaste
          push_cast
          nlinarith only [hwasteP, hwaste, hh]
  obtain ⟨P, hP, hwaste⟩ := hiter k le_rfl
  refine ⟨P, ?_, ?_⟩
  · rcases hP with hsmall | ⟨hbound, _⟩
    · exact hsmall
    · exact hbound.trans (mul_le_mul_of_nonneg_right hcontract (Nat.cast_nonneg U.card))
  · simpa only [c, mul_assoc] using hwaste

open Filter Topology

/-- Fixed nibble parameters, chosen in the order required by packing:
first the tolerated residual, then finitely many rounds, then regularity. -/
lemma nibble_parameters (r : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ (a : ℝ) (k : ℕ) (e : ℝ), 0 < a ∧ a ≤ 1/16 ∧
      (r : ℝ)*a ≤ 1/4 ∧ 0 < e ∧
      0 < (1-((r-1 : ℕ) : ℝ)*a)^k ∧
      (1+2*(r : ℝ)*a)^k*(e+8*(r : ℝ)^2*a^2*k) ≤
        (1-((r-1 : ℕ) : ℝ)*a)^k/4 ∧
      (1-a/2)^k ≤ d ∧ k*(16*(r : ℝ)+1)*a^2 ≤ d := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hd
    (Real.exp_lt_one_iff.mpr (show (-1/2 : ℝ) < 0 by norm_num))
  let Q : ℝ := Real.exp (-((r-1 : ℕ) : ℝ))^M
  let G : ℝ := Real.exp (2*(r : ℝ))^M
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  let e : ℝ := Q/(16*G)
  have he : 0 < e := by dsimp [e]; positivity
  have ha0 : Tendsto (fun n : ℕ ↦ (1 : ℝ)/n) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr (by simp)
  have ha2k : Tendsto (fun n : ℕ ↦ ((1 : ℝ)/n)^2*(n*M : ℕ)) atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ ↦ (1 : ℝ)/n * M) atTop (𝓝 0) by
      simpa using ha0.mul_const (M : ℝ)).congr' _
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
  have hq : Tendsto (fun n : ℕ ↦ (1-((r-1 : ℕ) : ℝ)*(1/n))^(n*M))
      atTop (𝓝 Q) := by
    simpa only [pow_mul, div_eq_mul_inv, one_mul, sub_eq_add_neg, neg_mul]
      using (Real.tendsto_one_add_div_pow_exp (-((r-1 : ℕ) : ℝ))).pow M
  have hg : Tendsto (fun n : ℕ ↦ (1+2*(r : ℝ)*(1/n))^(n*M))
      atTop (𝓝 G) := by
    simpa only [pow_mul, div_eq_mul_inv, one_mul]
      using (Real.tendsto_one_add_div_pow_exp (2*(r : ℝ))).pow M
  have hb : Tendsto (fun n : ℕ ↦ (1-(1/(n : ℝ))/2)^(n*M))
      atTop (𝓝 (Real.exp (-1/2)^M)) := by
    convert (Real.tendsto_one_add_div_pow_exp (-1/2)).pow M using 1
    ext n
    rw [pow_mul]
    congr 2
    ring
  have herr : Tendsto (fun n : ℕ ↦
      (1+2*(r : ℝ)*(1/n))^(n*M)*(e+8*(r : ℝ)^2*(1/n)^2*(n*M : ℕ)))
      atTop (𝓝 (G*e)) := by
    have ht : Tendsto (fun n : ℕ ↦ e+8*(r : ℝ)^2*((1/(n : ℝ))^2*(n*M : ℕ)))
        atTop (𝓝 e) := by
      simpa using tendsto_const_nhds.add (ha2k.const_mul (8*(r : ℝ)^2))
    simpa only [mul_assoc] using hg.mul ht
  have hw : Tendsto (fun n : ℕ ↦ (n*M : ℕ)*(16*(r : ℝ)+1)*(1/(n : ℝ))^2)
      atTop (𝓝 0) := by
    convert ha2k.const_mul (16*(r : ℝ)+1) using 1 <;> (try {ext n; ring_nf})
  have hgap : G*e < Q/4 := by dsimp [e]; field_simp; nlinarith
  have hparams : ∀ᶠ n : ℕ in atTop,
      0 < (1 : ℝ)/n ∧ (1 : ℝ)/n ≤ 1/16 ∧
      (r : ℝ)*(1/n) ≤ 1/4 ∧
      0 < (1-((r-1 : ℕ) : ℝ)*(1/n))^(n*M) ∧
      (1+2*(r : ℝ)*(1/n))^(n*M)*(e+8*(r : ℝ)^2*(1/n)^2*(n*M : ℕ)) ≤
        (1-((r-1 : ℕ) : ℝ)*(1/n))^(n*M)/4 ∧
      (1-(1/(n : ℝ))/2)^(n*M) ≤ d ∧
      (n*M : ℕ)*(16*(r : ℝ)+1)*(1/(n : ℝ))^2 ≤ d := by
    filter_upwards [eventually_ge_atTop 1, ha0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/16)),
      (ha0.const_mul (r : ℝ)).eventually (gt_mem_nhds (by norm_num : (r : ℝ)*0 < 1/4)),
      hq.eventually (lt_mem_nhds hQ),
      herr.eventually_lt (hq.div_const 4) hgap,
      hb.eventually (gt_mem_nhds hM), hw.eventually (gt_mem_nhds hd)] with n hn ha hr hq' he1 hb' hw'
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨by positivity, ha.le, hr.le, hq', ?_, hb'.le, hw'.le⟩
    exact he1.le
  obtain ⟨n, hn⟩ := hparams.exists
  exact ⟨1/(n : ℝ), n*M, e, hn.1, hn.2.1, hn.2.2.1, he, hn.2.2.2⟩

theorem almost_perfect_matching (r : ℕ) (hr : 1 ≤ r) {K₀ η : ℝ}
    (hK₀ : 0 ≤ K₀) (hη : 0 < η) :
    ∃ e T : ℝ, 0 < e ∧ 0 < T ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E],
    ∀ (U : Finset V) (S : Finset E) (A : E → Finset V) (D C : ℝ),
      T ≤ D → T ≤ (U.card : ℝ) → 0 ≤ C → C ≤ e*D →
      U.card*C ≤ K₀*D →
      (∀ i ∈ S, A i ⊆ U) → (∀ i ∈ S, (A i).card = r) →
      (∀ v ∈ U, |((incident S A v).card : ℝ)-D| ≤ e*D) →
      (∀ v ∈ U, ∀ w ∈ U, v ≠ w →
        ((incident S A v ∩ incident S A w).card : ℝ) ≤ C) →
      ∃ M ⊆ S, (M : Set E).Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (1-η)*(U.card : ℝ) ≤ r*(M.card : ℝ) := by
  let d : ℝ := η/4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨a,k,e₀,ha,ha16,hra,he₀,hq,hecap,hcontract,hwaste⟩ := nibble_parameters r hd
  let q : ℝ := (1-((r-1 : ℕ) : ℝ)*a)^k
  let K : ℝ := K₀/q
  have hq0 : 0 < q := hq
  have hK : 0 ≤ K := div_nonneg hK₀ hq0.le
  let e : ℝ := min e₀ (a*q)
  have he : 0 < e := lt_min he₀ (mul_pos ha hq0)
  let T : ℝ := max (1/q) (max (512*(r : ℝ)/(a*d))
    (16*(r : ℝ)^2*(K+1)^2/(a^5*d)))
  have hT1 : 1/q ≤ T := le_max_left _ _
  have hT2 : 512*(r : ℝ)/(a*d) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT3 : 16*(r : ℝ)^2*(K+1)^2/(a^5*d) ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hT : 0 < T := (by positivity : 0 < (1 : ℝ)/q).trans_le hT1
  refine ⟨e,T,he,hT,?_⟩
  intro V E instV instF instE U S A D C hD hn hC hCe hcode hsub hunif hdeg hcodeg
  have hD0 : 0 < D := hT.trans_le hD
  have hDmin : 1 ≤ q*D := by
    have hh := (div_le_iff₀ hq0).mp (hT1.trans hD)
    nlinarith only [hh]
  have hcap : (1+2*(r : ℝ)*a)^k*(e₀*D+8*(r : ℝ)^2*a^2*D*k) ≤ q*D/4 := by
    have hh := mul_le_mul_of_nonneg_right hecap hD0.le
    dsimp [q]
    nlinarith only [hh]
  have hCmin : C ≤ a*(q*D) := by
    calc C ≤ e*D := hCe
         _ ≤ (a*q)*D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le
         _ = _ := by ring
  have hcod : U.card*C ≤ K*(q*D) := by
    have heq : K*(q*D)=K₀*D := by dsimp [K]; field_simp
    rw [heq]
    exact hcode
  have hsize : 512*(r : ℝ) ≤ a*d*U.card := by
    have hh := (div_le_iff₀ (mul_pos ha hd)).mp (hT2.trans hn)
    nlinarith only [hh]
  have hmany : 16*(r : ℝ)^2*(K+1)^2 ≤ a^5*d*U.card := by
    have hh := (div_le_iff₀ (mul_pos (pow_pos ha _) hd)).mp (hT3.trans hn)
    nlinarith only [hh]
  have hdeg' : ∀ v ∈ U, |((incident S A v).card : ℝ)-D| ≤ e₀*D := by
    intro v hv
    exact (hdeg v hv).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  obtain ⟨P,hP,hwP⟩ := nibble_iteration U S A hr k hD0
    (mul_nonneg he₀.le hD0.le) hC ha ha16 hra hK hd hDmin hcap hCmin hcod
      hsize hmany hcontract hsub hunif hdeg' hcodeg
  refine ⟨P.chosen,P.chosen_sub,P.matching,?_⟩
  have hcard : (P.chosen.biUnion A).card = P.chosen.card*r := by
    rw [Finset.card_biUnion P.matching]
    calc
      _ = ∑ _i ∈ P.chosen, r := Finset.sum_congr rfl (fun i hi ↦ hunif i (P.chosen_sub hi))
      _ = _ := by simp
  have hsubset : P.vertices ∪ P.chosen.biUnion A ⊆ U := by
    refine Finset.union_subset P.vertices_sub ?_
    intro v hv
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
    exact hsub i (P.chosen_sub hi) hvi
  have hcount := Finset.card_sdiff_add_card_eq_card hsubset
  rw [Finset.card_union_of_disjoint P.separation, hcard] at hcount
  have hcount' : ((U \ (P.vertices ∪ P.chosen.biUnion A)).card : ℝ) +
      (P.vertices.card : ℝ) + P.chosen.card*r = U.card := by
    have hh : ((U \ (P.vertices ∪ P.chosen.biUnion A)).card : ℝ) +
      ((P.vertices.card : ℝ) + P.chosen.card*r) = U.card := by exact_mod_cast hcount
    linarith
  have hww := mul_le_mul_of_nonneg_right hwaste (Nat.cast_nonneg U.card)
  dsimp [d] at hP hww
  nlinarith only [hP,hwP,hww,hcount', show (0 : ℝ) ≤ U.card from Nat.cast_nonneg _, hη]

end Hypergraph

end Nibble
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Matching -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uV uE

namespace AsymptoticallyMinimalLittlewood.Nibble
noncomputable section
open scoped BigOperators
open Finset
variable {V : Type uV} {E : Type uE} [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
lemma pruned_degree_near (U B : Finset V) (S : Finset E) (A : E → Finset V)
    {D C e : ℝ} (hC : 0≤C) (hsub : ∀ i∈S, A i⊆U)
    (hdeg : ∀ v∈U\B, |((incident S A v).card : ℝ)-D|≤e*D/2)
    (hcode : ∀ v∈U, ∀ w∈U, v≠w → ((incident S A v∩incident S A w).card : ℝ)≤C)
    (hB : B⊆U) (hsmall : (B.card : ℝ)*C≤e*D/2) :
    ∀ v∈U\B, |((incident (restrictEdges S A (U\B)) A v).card : ℝ)-D|≤e*D := by
  intro v hv
  obtain ⟨hvU,hvB⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hdeg v hv)
  have hloss := degree_loss_deleting U B S A hC hsub v
    (fun w hw hne ↦ hcode v hvU w (hB hw) hne) hvB
  have hu : ((incident (restrictEdges S A (U\B)) A v).card : ℝ)≤(incident S A v).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    rw [incident_restrict] at hy
    exact (Finset.mem_filter.mp hy).1
  have heD : 0≤e*D := by
    have hh := (abs_nonneg (((incident S A v).card : ℝ)-D)).trans (hdeg v hv)
    linarith
  apply abs_le.mpr
  constructor <;> linarith

lemma matching_after_pruning (r : ℕ) (hr : 1≤r) {K₀ η : ℝ}
    (hK₀ : 0≤K₀) (hη : 0<η) :
    ∃ e T : ℝ, 0<e ∧ 0<T ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E],
    ∀ (U B : Finset V) (S : Finset E) (A : E → Finset V) (D C : ℝ),
      B⊆U → T≤D → T≤((U\B).card : ℝ) → 0≤C → C≤e*D →
      U.card*C≤K₀*D → B.card*C≤e*D/2 →
      (∀ i∈S, A i⊆U) → (∀ i∈S, (A i).card=r) →
      (∀ v∈U\B, |((incident S A v).card : ℝ)-D|≤e*D/2) →
      (∀ v∈U, ∀ w∈U, v≠w → ((incident S A v∩incident S A w).card : ℝ)≤C) →
      ∃ M⊆S, (M : Set E).Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (1-η)*((U\B).card : ℝ)≤r*(M.card : ℝ) := by
  obtain ⟨e,T,he,hT,h⟩ := almost_perfect_matching r hr hK₀ hη
  refine ⟨e,T,he,hT,?_⟩
  intro V E instV instF instE U B S A D C hB hD hn hC hCe hcode hsmall hsub hunif hdeg hpair
  have hcard : ((U\B).card : ℝ)≤U.card := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  obtain ⟨M,hM,hdis,hsize⟩ := h (U\B) (restrictEdges S A (U\B)) A D C hD hn hC hCe
    ((mul_le_mul_of_nonneg_right hcard hC).trans hcode)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hunif i (Finset.mem_filter.mp hi).1)
    (pruned_degree_near U B S A hC hsub hdeg hpair hB hsmall) (by
      intro v hv w hw hvw
      apply (Nat.cast_le.mpr (Finset.card_le_card (show
        incident (restrictEdges S A (U\B)) A v∩incident (restrictEdges S A (U\B)) A w ⊆
          incident S A v∩incident S A w from ?_))).trans
        (hpair v (Finset.mem_sdiff.mp hv).1 w (Finset.mem_sdiff.mp hw).1 hvw)
      intro i hi
      simp only [Finset.mem_inter,incident_restrict,Finset.mem_filter] at hi ⊢
      exact ⟨hi.1.1,hi.2.1⟩)
  exact ⟨M,fun i hi ↦ (Finset.mem_filter.mp (hM hi)).1,hdis,hsize⟩

end
end AsymptoticallyMinimalLittlewood.Nibble

end OAI

end

/-! ## OAI.Analysis.Littlewood.Averages -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uΩ uI uΛ uK uA uJ uY

namespace AsymptoticallyMinimalLittlewood
namespace Packing
noncomputable section
open scoped BigOperators
open Finset

section Average
variable {Ω : Type uΩ} [Fintype Ω] [Nonempty Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ ω, f ω)/(Fintype.card Ω)

lemma avg_const (c : ℝ) : avg (fun _ : Ω ↦ c) = c := by
  simp [avg, Fintype.card_ne_zero]
omit [Nonempty Ω] in
lemma avg_add (f g : Ω → ℝ) : avg (fun ω ↦ f ω+g ω)=avg f+avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]
omit [Nonempty Ω] in
lemma avg_sub (f g : Ω → ℝ) : avg (fun ω ↦ f ω-g ω)=avg f-avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]
omit [Nonempty Ω] in
lemma avg_mul_const (f : Ω → ℝ) (c : ℝ) : avg (fun ω ↦ f ω*c)=avg f*c := by
  simp [avg,← Finset.sum_mul]; ring
omit [Nonempty Ω] in
lemma avg_const_mul (c : ℝ) (f : Ω → ℝ) : avg (fun ω ↦ c*f ω)=c*avg f := by
  simpa only [mul_comm c] using avg_mul_const f c
omit [Nonempty Ω] in
lemma avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω≤g ω) : avg f≤avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ ↦ h ω)) (Nat.cast_nonneg _)
lemma avg_nonneg {f : Ω → ℝ} (h : ∀ ω, 0≤f ω) : 0≤avg f := by
  simpa only [avg_const] using avg_mono h
omit [Nonempty Ω] in
lemma avg_sum {I : Type uI} (S : Finset I) (f : I → Ω → ℝ) :
    avg (fun ω ↦ ∑ i ∈ S, f i ω)=∑ i ∈ S, avg (f i) := by
  dsimp [avg]
  rw [Finset.sum_comm,Finset.sum_div]
omit [Nonempty Ω] in
lemma avg_abs {f : Ω → ℝ} : |avg f|≤avg (fun ω ↦ |f ω|) := by
  have hc : |(Fintype.card Ω : ℝ)|=(Fintype.card Ω : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [avg,abs_div,hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma exists_le_avg (f : Ω → ℝ) : ∃ ω, f ω≤avg f := by
  have he : (∑ ω, f ω) = ∑ _ω : Ω, avg f := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,avg]
    field_simp
  obtain ⟨ω,_,h⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Ω)) he.le
  exact ⟨ω,h⟩

omit [Nonempty Ω] in
lemma avg_comm {Λ : Type uΛ} [Fintype Λ] [Nonempty Λ] (f : Ω → Λ → ℝ) :
    avg (fun ω ↦ avg (f ω))=avg (fun x ↦ avg (fun ω ↦ f ω x)) := by
  dsimp [avg]
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

omit [Nonempty Ω] in
lemma avg_prod_type {Λ : Type uΛ} [Fintype Λ] [Nonempty Λ] (f : Ω × Λ → ℝ) :
    avg f = avg (fun ω ↦ avg (fun x ↦ f (ω,x))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.sum_div]
  ring

lemma avg_prod_coordinate {K : Type uK} {A : Type uA} [Fintype K] [DecidableEq K] [Fintype A] [Nonempty A]
    (f : K → A → ℝ) : avg (fun ω : K → A ↦ ∏ k, f k (ω k)) = ∏ k, avg (f k) := by
  dsimp [avg]
  rw [← Fintype.prod_sum,Finset.prod_div_distrib]
  simp

lemma avg_prod_injective {K : Type uK} {J : Type uJ} {A : Type uA} [Fintype K] [DecidableEq K] [Fintype J] [Fintype A]
    [Nonempty A] (κ : J → K) (hκ : Function.Injective κ) (f : J → A → ℝ) :
    avg (fun ω : K → A ↦ ∏ j, f j (ω (κ j))) = ∏ j, avg (f j) := by
  classical
  let g : K → A → ℝ := fun k a ↦ if h : ∃ j, κ j=k then f h.choose a else 1
  have hg (j : J) (a : A) : g (κ j) a=f j a := by
    dsimp [g]
    split_ifs with h
    · congr 1
      exact hκ h.choose_spec
    · exact (h ⟨j,rfl⟩).elim
  have hprod (ω : K → A) : (∏ k, g k (ω k)) = ∏ j, f j (ω (κ j)) := by
    symm
    apply Fintype.prod_of_injective κ hκ
    · intro k hk
      simp [g,show ¬∃j, κ j=k from hk]
    · intro j
      exact (hg j (ω (κ j))).symm
  have hprod' : (∏ k, avg (g k)) = ∏ j, avg (f j) := by
    symm
    apply Fintype.prod_of_injective κ hκ
    · intro k hk
      simp [g,show ¬∃j,κ j=k from hk,avg_const]
    · intro j
      exact congrArg avg (funext (fun a ↦ (hg j a).symm))
  rw [← hprod']
  convert avg_prod_coordinate g using 1
  exact congrArg avg (funext (fun ω ↦ (hprod ω).symm))

/-- Good configurations contribute exactly c; all bad configurations carry
only a bounded contribution. This is the uniform first/second moment input. -/
lemma avg_error_on_bad (f : Ω → ℝ) (good : Ω → Prop) [DecidablePred good]
    {c : ℝ} (hc : 0≤c) (hc1 : c≤1) (hf : ∀ ω, 0≤f ω ∧ f ω≤1)
    (he : ∀ ω, good ω → f ω=c) :
    |avg f-c| ≤ avg (fun ω ↦ if good ω then 0 else 1) := by
  rw [← avg_const (Ω := Ω) c,← avg_sub]
  exact avg_abs.trans (avg_mono (fun ω ↦ by
    by_cases h : good ω
    · simp [h,he ω h]
    · simp only [h,ite_false]
      rw [abs_le]
      constructor <;> linarith [(hf ω).1,(hf ω).2]))

lemma avg_square_error {Z : Ω → ℝ} {p a : ℝ} (hp : 0≤p) (hp1 : p≤1)
    (hmean : |avg Z-p|≤a) (hsecond : |avg (fun ω ↦ Z ω^2)-p^2|≤a) :
    avg (fun ω ↦ (Z ω-p)^2) ≤ 3*a := by
  have he : avg (fun ω ↦ (Z ω-p)^2) =
      avg (fun ω ↦ Z ω^2)-2*p*avg Z+p^2 := by
    calc
      _ = avg (fun ω ↦ Z ω^2-(2*p)*Z ω+p^2) := by congr 1; funext ω; ring
      _ = _ := by rw [avg_add,avg_sub,avg_const_mul,avg_const]
  rw [he]
  have ha : 0≤a := (abs_nonneg _).trans hmean
  have hm := (abs_le.mp hmean).1
  have hs := (abs_le.mp hsecond).2
  nlinarith

omit [Nonempty Ω] in
lemma avg_chebyshev {Z : Ω → ℝ} (p : ℝ) {t : ℝ} (ht : 0<t) :
    avg (fun ω ↦ if t≤|Z ω-p| then 1 else 0) ≤
      avg (fun ω ↦ (Z ω-p)^2)/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht),← avg_mul_const]
  apply avg_mono
  intro ω
  split_ifs with h
  · nlinarith [sq_abs (Z ω-p)]
  · simp only [zero_mul]; positivity

omit [Nonempty Ω] in
lemma avg_mul_avg {Λ : Type uΛ} [Fintype Λ] [Nonempty Λ]
    (f : Ω → ℝ) (g : Λ → ℝ) :
    avg f*avg g = avg (fun x : Ω × Λ ↦ f x.1*g x.2) := by
  rw [avg_prod_type]
  simp_rw [avg_const_mul,avg_mul_const]

omit [Nonempty Ω] in
lemma avg_square {Y : Type uY} [Fintype Y] [Nonempty Y] (f : Y → Ω → ℝ) :
    avg (fun ω ↦ (avg (fun y ↦ f y ω))^2) =
      avg (fun yy : Y × Y ↦ avg (fun ω ↦ f yy.1 ω*f yy.2 ω)) := by
  simp_rw [pow_two,avg_mul_avg]
  exact avg_comm _

/-- Unconditional moments suffice: pruning all atypical candidate centers
only enlarges the deleted set, so no conditional-probability axiom is used. -/
lemma moments_from_good {Y : Type uY} [Fintype Y] [Nonempty Y]
    (f : Y → Ω → ℝ) (good : Y → Prop) (good₂ : Y × Y → Prop)
    [DecidablePred good] [DecidablePred good₂] {p a : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hf : ∀ y ω, 0≤f y ω ∧ f y ω≤1)
    (hfirst : ∀ y, good y → avg (f y)=p)
    (hsecond : ∀ yy, good₂ yy → avg (fun ω ↦ f yy.1 ω*f yy.2 ω)=p^2)
    (hbad : avg (fun y ↦ if good y then 0 else 1)≤a)
    (hbad₂ : avg (fun yy ↦ if good₂ yy then 0 else 1)≤a) :
    avg (fun ω ↦ (avg (fun y ↦ f y ω)-p)^2) ≤ 3*a := by
  have hb (y) : 0≤avg (f y) ∧ avg (f y)≤1 :=
    ⟨avg_nonneg (fun ω ↦ (hf y ω).1),by
      rw [← avg_const (Ω := Ω) 1]; exact avg_mono (fun ω ↦ (hf y ω).2)⟩
  have hb₂ (yy : Y × Y) : 0≤avg (fun ω ↦ f yy.1 ω*f yy.2 ω) ∧
      avg (fun ω ↦ f yy.1 ω*f yy.2 ω)≤1 := by
    constructor
    · exact avg_nonneg (fun ω ↦ mul_nonneg (hf _ _).1 (hf _ _).1)
    · rw [← avg_const (Ω := Ω) 1]
      exact avg_mono (fun ω ↦ (mul_le_of_le_one_left (hf _ _).1 (hf _ _).2).trans (hf _ _).2)
  apply avg_square_error hp hp1
  · rw [avg_comm]
    exact (avg_error_on_bad _ good hp hp1 hb hfirst).trans hbad
  · rw [avg_square]
    exact (avg_error_on_bad _ good₂ (sq_nonneg _) (by nlinarith) hb₂ hsecond).trans hbad₂

omit [Nonempty Ω] in
lemma avg_bad_union {I : Type uI} (S : Finset I) (P : I → Ω → Prop)
    [∀ i, DecidablePred (P i)] :
    avg (fun ω ↦ if ∃ i∈S, P i ω then 1 else 0) ≤
      ∑ i∈S, avg (fun ω ↦ if P i ω then 1 else 0) := by
  classical
  rw [← avg_sum]
  apply avg_mono
  intro ω
  split_ifs with h
  · obtain ⟨i,hi,hP⟩ := h
    exact (show (1 : ℝ) ≤ (if P i ω then 1 else 0) by simp [hP]).trans
      (Finset.single_le_sum (f := fun j ↦ if P j ω then (1 : ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) hi)
  · exact Finset.sum_nonneg (fun j _ ↦ by split_ifs <;> norm_num)

end Average
end
end Packing
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.FiniteRank -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uK uV uι uW uJ

namespace AsymptoticallyMinimalLittlewood
namespace Packing
noncomputable section
open scoped BigOperators
open Finset

section Linear
variable {K : Type uK} {V : Type uV} [Field K] [AddCommGroup V] [Module K V]

lemma functional_surjective {f : V →ₗ[K] K} (hf : f≠0) : Function.Surjective f := by
  obtain ⟨e,he⟩ : ∃ e, f e≠0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  intro a
  refine ⟨(a/f e) • e,?_⟩
  simp [he]

lemma nonparallel_pair_surjective {f g : V →ₗ[K] K} (hf : f≠0)
    (hfg : ∀ c : K, g≠c • f) : Function.Surjective (f.prod g) := by
  obtain ⟨e,he⟩ := functional_surjective hf (1 : K)
  have hk : ∃ y, f y=0 ∧ g y≠0 := by
    by_contra h
    push Not at h
    apply hfg (g e)
    ext x
    have hfx : f (x-f x • e)=0 := by simp [he]
    have hg := h _ hfx
    simp only [map_sub,map_smul,smul_eq_mul] at hg
    change g x=g e*f x
    exact (sub_eq_zero.mp hg).trans (mul_comm _ _)
  obtain ⟨y,hy,hgy⟩ := hk
  rintro ⟨a,b⟩
  refine ⟨a • e + ((b-a*g e)/g y) • y,?_⟩
  ext <;> simp [LinearMap.prod_apply,he,hy,hgy]

def dotForm {ι : Type uι} [Fintype ι] (a : ι → K) : (ι → K) →ₗ[K] K where
  toFun := dotProduct a
  map_add' := fun x y ↦ dotProduct_add a x y
  map_smul' := fun c x ↦ by simp [dotProduct, Finset.mul_sum, mul_left_comm]

@[simp] lemma dotForm_apply {ι : Type uι} [Fintype ι] (a x : ι → K) :
    dotForm a x=dotProduct a x := rfl

lemma pair_surjective_of_minor {ι : Type uι} [Fintype ι]
    (a b : ι → K) {i j : ι} (h : a i*b j-a j*b i≠0) :
    Function.Surjective ((dotForm a).prod (dotForm b)) := by
  classical
  have ha : dotForm a≠0 := by
    intro hz
    have hai : a i=0 := by
      simpa using congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single i 1)) hz
    have haj : a j=0 := by
      simpa using congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single j 1)) hz
    exact h (by simp [hai,haj])
  apply nonparallel_pair_surjective ha
  intro c hc
  have hbi : b i=c*a i := by
    simpa using congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single i 1)) hc
  have hbj : b j=c*a j := by
    simpa using congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single j 1)) hc
  apply h
  rw [hbi,hbj]
  ring

lemma exists_nonzero_minor {ι : Type uι} (a b : ι → K)
    (ha : a≠0) (hnp : ∀ c : K, b≠c • a) :
    ∃ i j, a i*b j-a j*b i≠0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i≠0 := by
    by_contra h; push Not at h; exact ha (funext h)
  by_contra h
  push Not at h
  apply hnp (b i/a i)
  ext j
  have he := h i j
  change b j=(b i/a i)*a j
  field_simp
  linear_combination he

end Linear

section Counting
variable {V : Type uV} {W : Type uW} [AddGroup V] [AddGroup W] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def fiber (f : V → W) (w : W) : Finset V := Finset.univ.filter (fun v ↦ f v=w)

omit [AddGroup V] [AddGroup W] [Fintype W] [DecidableEq V] in
@[simp] lemma mem_fiber {f : V → W} {v : V} {w : W} : v∈fiber f w ↔ f v=w := by
  simp [fiber]

omit [Fintype W] [DecidableEq V] in
lemma fiber_card_eq (f : V →+ W) (hf : Function.Surjective f) (x y : W) :
    (fiber f x).card=(fiber f y).card :=
  AddMonoidHom.card_fiber_eq_of_mem_range f (hf x) (hf y)

omit [DecidableEq V] in
lemma fiber_card_mul (f : V →+ W) (hf : Function.Surjective f) (w : W) :
    Fintype.card W*(fiber f w).card=Fintype.card V := by
  have hc : Fintype.card V=∑ y : W, (fiber f y).card := by
    simpa only [Finset.card_univ,fiber] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset W)) (f := f) (by simp))
  simp_rw [fiber_card_eq f hf _ w] at hc
  simpa using hc.symm

omit [Fintype W] [DecidableEq V] in
lemma fiber_nonempty (f : V →+ W) (hf : Function.Surjective f) (w : W) :
    (fiber f w).Nonempty := by
  obtain ⟨v,hv⟩ := hf w
  exact ⟨v,by simp [hv]⟩

end Counting

section PairCounting
variable {K : Type uK} {V : Type uV} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]

omit [Fintype K] [DecidableEq V] in
lemma joint_fiber_eq (f g : V →ₗ[K] K) (s t : K) :
    (fiber f s).filter (fun v ↦ g v=t) = fiber (f.prod g) (s,t) := by
  ext v
  simp [fiber,Prod.ext_iff]

omit [Fintype K] [DecidableEq V] in
lemma conditional_fiber_card (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) (s t u : K) :
    ((fiber f s).filter (fun v ↦ g v=t)).card =
    ((fiber f s).filter (fun v ↦ g v=u)).card := by
  simp only [joint_fiber_eq]
  exact fiber_card_eq (f.prod g).toAddMonoidHom hfg _ _

omit [DecidableEq V] in
lemma conditional_fiber_count (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) (s t : K) :
    Fintype.card K*((fiber f s).filter (fun v ↦ g v=t)).card=(fiber f s).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := fiber f s)
    (t := (Finset.univ : Finset K)) (f := g) (by simp)
  simp_rw [conditional_fiber_card f g hfg s _ t] at h
  simpa using h.symm

omit [Fintype K] [DecidableEq V] in
lemma conditional_card_event (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) (s : K) (S : Finset K) :
    ((fiber f s).filter (fun v ↦ g v∈S)).card =
      S.card*((fiber f s).filter (fun v ↦ g v=0)).card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (fiber f s).filter (fun v ↦ g v∈S)) (t := S) (f := g)
    (by intro v hv; exact (Finset.mem_filter.mp hv).2)
  have he (t : K) (ht : t ∈ S) :
      (((fiber f s).filter (fun v ↦ g v∈S)).filter (fun v ↦ g v=t))=
      ((fiber f s).filter (fun v ↦ g v=t)) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · exact fun h ↦ ⟨h.1.1,h.2⟩
    · rintro ⟨hv,hv'⟩; exact ⟨⟨hv,hv' ▸ ht⟩,hv'⟩
  rw [h]
  calc
    _ = ∑ _t ∈ S, ((fiber f s).filter (fun v ↦ g v=0)).card := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [he t ht,conditional_fiber_card f g hfg s t 0]
    _ = _ := by simp

end PairCounting
section PrimeRanks

lemma int_cast_ne_zero_of_large_prime {q : ℕ} [Fact q.Prime] {z : ℤ}
    (hz : z≠0) (hq : z.natAbs<q) : (z : ZMod q)≠0 := by
  intro h
  have hd : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h
  apply hz
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hq)

lemma pair_surjective_integer_minor {ι : Type uι} [Fintype ι]
    (a b : ι → ℤ) {i j : ι} (h : a i*b j-a j*b i≠0)
    {q : ℕ} [Fact q.Prime] (hq : (a i*b j-a j*b i).natAbs<q) :
    Function.Surjective ((dotForm (fun k ↦ (a k : ZMod q))).prod
      (dotForm (fun k ↦ (b k : ZMod q)))) := by
  apply pair_surjective_of_minor (i := i) (j := j)
  convert int_cast_ne_zero_of_large_prime h hq using 1 ; push_cast ; rfl

/-- The excluded-prime set is replaced by a concrete size threshold; this
suffices because only existence of one sufficiently large prime is needed. -/
lemma integer_rows_eventual_pair_rank {ι : Type uι} {J : Type uJ} [Fintype ι] [Fintype J]
    (a : J → ι → ℤ)
    (ha : ∀ j, (fun k ↦ (a j k : ℚ)) ≠ 0)
    (hnp : ∀ j l, j≠l → ∀ c : ℚ,
      (fun k ↦ (a l k : ℚ)) ≠ c • (fun k ↦ (a j k : ℚ))) :
    ∃ Q : ℕ, ∀ q : ℕ, ∀ (_hq : Fact q.Prime), Q<q →
      ∀ j l, j≠l → Function.Surjective
        ((dotForm (fun k ↦ (a j k : ZMod q))).prod
         (dotForm (fun k ↦ (a l k : ZMod q)))) := by
  classical
  let Q := ∑ j : J, ∑ l : J, ∑ k : ι, ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs
  refine ⟨Q,?_⟩
  intro q hq hQ j l hjl
  obtain ⟨k,h,hm⟩ := exists_nonzero_minor (fun k ↦ (a j k : ℚ))
    (fun k ↦ (a l k : ℚ)) (ha j) (hnp j l hjl)
  have hi : a j k*a l h-a j h*a l k≠0 := by
    intro hz
    apply hm
    exact_mod_cast hz
  apply pair_surjective_integer_minor _ _ hi
  apply lt_of_le_of_lt _ hQ
  calc
    _ ≤ ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs :=
      Finset.single_le_sum (f := fun h : ι ↦ (a j k*a l h-a j h*a l k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
    _ ≤ ∑ k : ι, ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs :=
      Finset.single_le_sum (f := fun k : ι ↦ ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ ∑ l : J, ∑ k : ι, ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs :=
      Finset.single_le_sum (f := fun l : J ↦ ∑ k : ι, ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
    _ ≤ Q := by
      dsimp [Q]
      exact Finset.single_le_sum (f := fun j : J ↦ ∑ l : J, ∑ k : ι, ∑ h : ι, (a j k*a l h-a j h*a l k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

end PrimeRanks

end
end Packing
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Chunks -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uJ

namespace AsymptoticallyMinimalLittlewood
namespace Packing
noncomputable section
open scoped BigOperators
open Finset

lemma choose_odd_lengths {J : Type uJ} [Fintype J] [Nonempty J]
    (w : J → ℝ) (hw : ∀ j, 0<w j) (hs : 2*∑ j, w j<1) :
    ∃ d : J → ℕ, ∀ i, w i < (2*(d i : ℝ)+1)/(2*∑ j, (2*(d j : ℝ)+1)) := by
  let r : ℝ := Fintype.card J
  have hr : 0<r := Nat.cast_pos.mpr Fintype.card_pos
  let M : ℝ := (3*r+1)/(1-2*∑ j, w j)
  have hM : 0<M := by dsimp [M]; positivity
  let d : J → ℕ := fun j ↦ ⌈M*w j⌉₊
  have hdi (i : J) : M*w i ≤ (d i : ℝ) := Nat.le_ceil _
  have hdi' (i : J) : (d i : ℝ)<M*w i+1 := Nat.ceil_lt_add_one (mul_pos hM (hw i)).le
  have hL : (∑ j, (2*(d j : ℝ)+1)) < M := by
    have hlt : (∑ j, (2*(d j : ℝ)+1)) < ∑ j, (2*(M*w j)+3) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
      intro j _; linarith [hdi' j]
    have he : (∑ j, (2*(M*w j)+3)) = 2*M*(∑ j, w j)+3*r := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      dsimp [r]; ring
    rw [he] at hlt
    have heM : M*(1-2*∑ j, w j)=3*r+1 := by
      dsimp [M]; field_simp [ne_of_gt (sub_pos.mpr hs)]
    nlinarith
  refine ⟨d,?_⟩
  intro i
  have hL0 : 0<(∑ j, (2*(d j : ℝ)+1)) :=
    Finset.sum_pos (fun j _ ↦ by positivity) Finset.univ_nonempty
  rw [lt_div_iff₀ (by positivity)]
  have hmul := mul_lt_mul_of_pos_right hL (hw i)
  nlinarith [hdi i]

variable {r : ℕ}
def slotPrefix (L : Fin r → ℕ) (i : Fin r) : ℕ := ∑ j ∈ Finset.Iio i, L j

def periodLength (L : Fin r → ℕ) : ℕ := ∑ j, L j

lemma prefix_add_length_le (L : Fin r → ℕ) (i : Fin r) :
    slotPrefix L i+L i ≤ periodLength L := by
  classical
  have hi : i∉Finset.Iio i := by simp
  dsimp [slotPrefix,periodLength]
  rw [add_comm,← Finset.sum_insert hi]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma prefix_separated (L : Fin r → ℕ) {i j : Fin r} (hij : i<j) :
    slotPrefix L i+L i ≤ slotPrefix L j := by
  classical
  have hi : i∉Finset.Iio i := by simp
  change (∑ k ∈ Finset.Iio i, L k)+L i ≤ ∑ k ∈ Finset.Iio j, L k
  rw [add_comm,← Finset.sum_insert hi]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  rcases Finset.mem_insert.mp hk with h | h
  · subst k; simpa using hij
  · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp h) hij)

/-- Site immediately to the left of a slot. The actual sites are
left+1,...,left+L_i. Each full chunk keeps R-1 translated periods. -/
def slotLeft (L : Fin r → ℕ) (R : ℕ) (shift chunk period : ℕ) (i : Fin r) : ℕ :=
  chunk*(R*periodLength L)+period*periodLength L+shift+slotPrefix L i

lemma slotLeft_bounds (L : Fin r → ℕ) (R : ℕ) {shift chunk period : ℕ}
    (hs : shift<periodLength L) (hp : period+1<R) (i : Fin r) :
    chunk*(R*periodLength L) ≤ slotLeft L R shift chunk period i ∧
    slotLeft L R shift chunk period i+L i < (chunk+1)*(R*periodLength L) := by
  have hi := prefix_add_length_le L i
  have hp' : (period+2)*periodLength L ≤ R*periodLength L :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp [slotLeft]
  constructor
  · omega
  · simp only [Nat.add_mul] at hp' ⊢
    omega

lemma slots_separated_same_chunk (L : Fin r → ℕ) (R shift chunk : ℕ)
    {p q : ℕ} {i j : Fin r} (h : p<q ∨ p=q ∧ i<j) :
    slotLeft L R shift chunk p i+L i ≤ slotLeft L R shift chunk q j := by
  have hi := prefix_add_length_le L i
  dsimp [slotLeft]
  rcases h with h | ⟨rfl,h⟩
  · have hp : (p+1)*periodLength L ≤ q*periodLength L :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hp
    omega
  · have hj := prefix_separated L h
    omega

lemma slots_separated_chunks (L : Fin r → ℕ) (R : ℕ) {s t k l p q : ℕ}
    (hs : s<periodLength L) (hp : p+1<R) (hkl : k<l) (i j : Fin r) :
    slotLeft L R s k p i+L i < slotLeft L R t l q j := by
  have hleft := (slotLeft_bounds L R (chunk := k) hs hp i).2
  have hle : (k+1)*(R*periodLength L) ≤ l*(R*periodLength L) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp [slotLeft] at *
  omega

def signedSite (q : ℕ) (e : Bool) (x : ℕ) : ZMod q := if e then x else -x

lemma signedSite_injective {q A x y : ℕ} (hq : 2*A<q)
    (hx : 0<x) (hxA : x≤A) (hy : 0<y) (hyA : y≤A) (e f : Bool) :
    signedSite q e x=signedSite q f y ↔ e=f ∧ x=y := by
  have hxy : x+y<q := by omega
  have hn : (x : ZMod q)≠-(y : ZMod q) := by
    intro h
    have hz : ((x+y : ℕ) : ZMod q)=0 := by push_cast; rw [h]; simp
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have he := Nat.eq_zero_of_dvd_of_lt hd hxy
    omega
  have heq : (x : ZMod q)=(y : ZMod q) ↔ x=y := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt (by omega : x<q),Nat.mod_eq_of_lt (by omega : y<q)]
  cases e <;> cases f <;> simp [signedSite,heq,hn, neg_eq_iff_eq_neg]

abbrev oddLengths (d : Fin r → ℕ) : Fin r → ℕ := fun i ↦ 2*d i+1

def siteCenter (d : Fin r → ℕ) (R shift chunk period : ℕ) (i : Fin r) : ℕ :=
  slotLeft (oddLengths d) R shift chunk period i+d i+1

lemma periodLength_pos (d : Fin r → ℕ) (i : Fin r) : 0<periodLength (oddLengths d) := by
  have h := prefix_add_length_le (oddLengths d) i
  dsimp [oddLengths] at h
  omega

lemma centerOffset_bounds (d : Fin r → ℕ) (i : Fin r) :
    0<slotPrefix (oddLengths d) i+d i+1 ∧
    slotPrefix (oddLengths d) i+d i+1≤periodLength (oddLengths d) := by
  have h := prefix_add_length_le (oddLengths d) i
  dsimp [oddLengths] at h
  omega

lemma siteCenter_bounds (d : Fin r → ℕ) {R shift chunk period : ℕ}
    (hs : shift<periodLength (oddLengths d)) (hp : period+1<R) (i : Fin r) :
    chunk*(R*periodLength (oddLengths d)) < siteCenter d R shift chunk period i ∧
    siteCenter d R shift chunk period i < (chunk+1)*(R*periodLength (oddLengths d)) := by
  obtain ⟨hlo,hhi⟩ := slotLeft_bounds (oddLengths d) R (chunk := chunk) hs hp i
  dsimp [siteCenter,oddLengths] at *
  omega

lemma siteCenter_chunk (d : Fin r → ℕ) {R shift chunk period : ℕ}
    (hs : shift<periodLength (oddLengths d)) (hp : period+1<R) (i : Fin r) :
    siteCenter d R shift chunk period i / (R*periodLength (oddLengths d)) = chunk := by
  have hR : 0<R := by omega
  have hL := periodLength_pos d i
  have hc := (siteCenter_bounds d (chunk := 0) hs hp i).2
  dsimp [siteCenter,slotLeft] at hc ⊢
  simp only [Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.one_mul] at hc
  have he : chunk*(R*periodLength (oddLengths d))+period*periodLength (oddLengths d)+shift+
      slotPrefix (oddLengths d) i+d i+1 =
      (period*periodLength (oddLengths d)+shift+slotPrefix (oddLengths d) i+d i+1)+
      chunk*(R*periodLength (oddLengths d)) := by omega
  rw [he,Nat.add_mul_div_right _ _ (mul_pos hR hL),Nat.div_eq_of_lt hc]
  simp

lemma interior_center_exists (d : Fin r → ℕ) {R t : ℕ}
    (ht : t<(R-2)*periodLength (oddLengths d)) (i : Fin r) :
    ∃ p s : ℕ, p+1<R ∧ s<periodLength (oddLengths d) ∧
      p*periodLength (oddLengths d)+s+slotPrefix (oddLengths d) i+d i+1 =
        periodLength (oddLengths d)+1+t := by
  let L := periodLength (oddLengths d)
  let c := slotPrefix (oddLengths d) i+d i+1
  have hL : 0<L := periodLength_pos d i
  have hc := centerOffset_bounds d i
  change 0<c ∧ c≤L at hc
  let u := L+1+t-c
  have hR : 2<R := by
    by_contra h
    have he : R-2=0 := by omega
    rw [he,Nat.zero_mul] at ht
    omega
  have hu : u<(R-1)*L := by
    have he : (R-1)*L=(R-2)*L+L := by
      rw [show R-1=(R-2)+1 by omega,Nat.add_mul,Nat.one_mul]
    dsimp [u,L] at *
    omega
  refine ⟨u/L,u%L,?_,Nat.mod_lt _ hL,?_⟩
  · have hh := (Nat.div_lt_iff_lt_mul hL).mpr hu
    omega
  · have he := Nat.mod_add_div u L
    rw [Nat.mul_comm L] at he
    have hcu : c≤L+1+t := by omega
    dsimp [u,c,L] at *
    omega

def interiorSite (d : Fin r → ℕ) (R k t : ℕ) : ℕ :=
  k*(R*periodLength (oddLengths d))+periodLength (oddLengths d)+1+t

lemma interiorSite_bounds (d : Fin r → ℕ) {R k t : ℕ} (i : Fin r)
    (ht : t<(R-2)*periodLength (oddLengths d)) :
    k*(R*periodLength (oddLengths d)) < interiorSite d R k t ∧
    interiorSite d R k t < (k+1)*(R*periodLength (oddLengths d)) := by
  obtain ⟨p,s,hp,hs,he⟩ := interior_center_exists d ht i
  have he' : interiorSite d R k t=siteCenter d R s k p i := by
    dsimp [interiorSite,siteCenter,slotLeft]
    omega
  rw [he']
  exact siteCenter_bounds d hs hp i

lemma interiorSite_chunk (d : Fin r → ℕ) {R k t : ℕ} (i : Fin r)
    (ht : t<(R-2)*periodLength (oddLengths d)) :
    interiorSite d R k t/(R*periodLength (oddLengths d))=k := by
  obtain ⟨p,s,hp,hs,he⟩ := interior_center_exists d ht i
  have he' : interiorSite d R k t=siteCenter d R s k p i := by
    dsimp [interiorSite,siteCenter,slotLeft]
    omega
  rw [he']
  exact siteCenter_chunk d hs hp i

lemma interior_signed_injective (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q) :
    Function.Injective (fun x : (Fin K × Fin ((R-2)*periodLength (oddLengths d))) × Bool ↦
      signedSite q x.2 (interiorSite d R x.1.1 x.1.2)) := by
  rintro ⟨⟨k,t⟩,e⟩ ⟨⟨l,u⟩,f⟩ he
  have hk := interiorSite_bounds d (k := (k : ℕ)) i t.isLt
  have hl := interiorSite_bounds d (k := (l : ℕ)) i u.isLt
  have hk' : interiorSite d R k t ≤ K*(R*periodLength (oddLengths d)) :=
    hk.2.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hl' : interiorSite d R l u ≤ K*(R*periodLength (oddLengths d)) :=
    hl.2.le.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hef,he'⟩ := (signedSite_injective hq (by omega) hk' (by omega) hl' e f).mp he
  have hkl : (k : ℕ)=(l : ℕ) := by
    have hc := congrArg (fun c ↦ c/(R*periodLength (oddLengths d))) he'
    simpa only [interiorSite_chunk d i t.isLt,interiorSite_chunk d i u.isLt] using hc
  have htu : (t : ℕ)=(u : ℕ) := by
    dsimp [interiorSite] at he'
    rw [hkl] at he'
    omega
  cases Fin.ext hkl
  cases Fin.ext htu
  cases hef
  rfl

abbrev SlotChoices (d : Fin r → ℕ) (K : ℕ) :=
  Fin K → Fin (periodLength (oddLengths d)) × Bool

def slotHit (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (ω : SlotChoices d K) (u : ZMod q) : Prop :=
  ∃ k : Fin K, ∃ p : Fin (R-1),
    u=signedSite q (ω k).2 (siteCenter d R (ω k).1 k p i)

lemma interior_hit_coordinate (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q)
    (k : Fin K) (t : Fin ((R-2)*periodLength (oddLengths d))) (e : Bool) :
    ∃ s : Fin (periodLength (oddLengths d)), ∀ ω : SlotChoices d K,
      slotHit d R K q i ω (signedSite q e (interiorSite d R k t)) ↔ ω k=(s,e) := by
  obtain ⟨p,s,hp,hs,he⟩ := interior_center_exists d t.isLt i
  let p₀ : Fin (R-1) := ⟨p,by omega⟩
  let s₀ : Fin (periodLength (oddLengths d)) := ⟨s,hs⟩
  have he' : interiorSite d R k t=siteCenter d R s₀ k p₀ i := by
    dsimp [interiorSite,siteCenter,slotLeft,s₀,p₀]
    omega
  refine ⟨s₀,?_⟩
  intro ω
  constructor
  · rintro ⟨l,u,hu⟩
    have hk := interiorSite_bounds d (k := (k : ℕ)) i t.isLt
    have hl := siteCenter_bounds d (R := R) (chunk := (l : ℕ)) (period := (u : ℕ)) (ω l).1.isLt (by have := u.isLt; omega) i
    have hk' : interiorSite d R k t≤K*(R*periodLength (oddLengths d)) :=
      hk.2.le.trans (Nat.mul_le_mul_right _ (by omega))
    have hl' : siteCenter d R (ω l).1 l u i≤K*(R*periodLength (oddLengths d)) :=
      hl.2.le.trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨hes,hc⟩ := (signedSite_injective hq (by omega) hk' (by omega) hl' e (ω l).2).mp hu
    have hkl : (k : ℕ)=(l : ℕ) := by
      have hc' := congrArg (fun n ↦ n/(R*periodLength (oddLengths d))) hc
      simpa only [interiorSite_chunk d i t.isLt,
        siteCenter_chunk d (R := R) (period := (u : ℕ)) (ω l).1.isLt (by have := u.isLt; omega) i] using hc'
    have hkl' : k=l := Fin.ext hkl
    subst l
    have hp' : p*periodLength (oddLengths d)+s=
        (u : ℕ)*periodLength (oddLengths d)+(ω k).1 := by
      rw [he'] at hc
      dsimp [siteCenter,slotLeft,p₀,s₀] at hc
      omega
    have hmod := congrArg (fun n ↦ n%periodLength (oddLengths d)) hp'
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hs, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (ω k).1.isLt] at hmod
    apply Prod.ext
    · exact Fin.ext hmod.symm
    · exact hes.symm
  · intro hω
    refine ⟨k,p₀,?_⟩
    rw [hω]
    exact congrArg (signedSite q e) he'

/-- The finite residue neighborhood used to detect same-chunk collisions. -/
def shortResidues (q B : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (-(B : ℤ)) B).image (fun c : ℤ ↦ (c : ZMod q))

lemma shortResidues_card (q B : ℕ) : (shortResidues q B).card≤2*B+1 := by
  apply Finset.card_image_le.trans
  simp [Int.card_Icc]
  omega

lemma same_chunk_collision (d : Fin r → ℕ) (R q : ℕ) (i : Fin r)
    {k t u : ℕ} (ht : t<(R-2)*periodLength (oddLengths d))
    (hu : u<(R-2)*periodLength (oddLengths d)) (e f : Bool) :
    signedSite q e (interiorSite d R k t)+signedSite q f (interiorSite d R k u)
      ∈shortResidues q (R*periodLength (oddLengths d)) ∨
    signedSite q e (interiorSite d R k t)-signedSite q f (interiorSite d R k u)
      ∈shortResidues q (R*periodLength (oddLengths d)) := by
  have ht' := interiorSite_bounds d (k := k) i ht
  have hu' := interiorSite_bounds d (k := k) i hu
  simp only [Nat.add_mul, Nat.one_mul] at ht' hu'
  let a : ℤ := interiorSite d R k t
  let b : ℤ := interiorSite d R k u
  have hdiff : a-b∈Finset.Icc (-(R*periodLength (oddLengths d) : ℕ) : ℤ)
      (R*periodLength (oddLengths d)) := by
    simp only [Finset.mem_Icc]
    dsimp [a,b]

    constructor <;> omega
  have hdiff' : b-a∈Finset.Icc (-(R*periodLength (oddLengths d) : ℕ) : ℤ)
      (R*periodLength (oddLengths d)) := by
    simp only [Finset.mem_Icc] at hdiff ⊢
    constructor <;> omega
  have hd : ((a-b : ℤ) : ZMod q)∈shortResidues q (R*periodLength (oddLengths d)) :=
    Finset.mem_image.mpr ⟨a-b,hdiff,rfl⟩
  have hd' : ((b-a : ℤ) : ZMod q)∈shortResidues q (R*periodLength (oddLengths d)) :=
    Finset.mem_image.mpr ⟨b-a,hdiff',rfl⟩
  dsimp [a,b] at hd hd'
  push_cast at hd hd'
  cases e <;> cases f <;> simp only [signedSite,Bool.false_eq_true,↓reduceIte]
  · exact Or.inr (by simpa only [sub_eq_add_neg,neg_neg,add_comm] using hd')
  · exact Or.inl (by simpa only [sub_eq_add_neg,add_comm] using hd')
  · exact Or.inl (by simpa only [sub_eq_add_neg] using hd)
  · exact Or.inr hd

end
end Packing
end AsymptoticallyMinimalLittlewood

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset
variable {r : ℕ}

abbrev InteriorCatalog (d : Fin r → ℕ) (R K : ℕ) :=
  Fin K × Fin ((R-2)*periodLength (oddLengths d)) × Bool

def catalogValue (d : Fin r → ℕ) (R K q : ℕ) (c : InteriorCatalog d R K) : ZMod q :=
  signedSite q c.2.2 (interiorSite d R c.1 c.2.1)

def catalogSet (d : Fin r → ℕ) (R K q : ℕ) : Finset (ZMod q) :=
  Finset.univ.image (catalogValue d R K q)

lemma catalogValue_injective (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q) :
    Function.Injective (catalogValue d R K q) := by
  rintro ⟨k,t,b⟩ ⟨l,u,e⟩ h
  have hh : ((k,t),b)=((l,u),e) := interior_signed_injective d R K q i hq h
  obtain ⟨hkt,hbe⟩ := Prod.mk.inj hh
  cases hkt
  cases hbe
  rfl

lemma catalogSet_card (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q) :
    (catalogSet d R K q).card=2*K*((R-2)*periodLength (oddLengths d)) := by
  rw [catalogSet,Finset.card_image_of_injective _ (catalogValue_injective d R K q i hq)]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

lemma catalog_chunk_system (d : Fin r → ℕ) (R K q : ℕ) [NeZero q] (i₀ : Fin r)
    (hK : 0<K) (hq : 2*(K*(R*periodLength (oddLengths d)))<q) :
    ∃ chunk : ZMod q → Fin K,
      (∀ c : InteriorCatalog d R K, chunk (catalogValue d R K q c)=c.1) ∧
      (∀ i t, t∈catalogSet d R K q →
        ∃ a : Fin (periodLength (oddLengths d)) × Bool,
          ∀ ω : SlotChoices d K, slotHit d R K q i ω t ↔ ω (chunk t)=a) ∧
      (∀ k, (Finset.univ.filter (fun t : ZMod q ↦ chunk t=k)).card≤
        q-(catalogSet d R K q).card+2*((R-2)*periodLength (oddLengths d))) ∧
      (∀ t∈catalogSet d R K q, ∀ u∈catalogSet d R K q, chunk t=chunk u →
        t+u∈shortResidues q (R*periodLength (oddLengths d)) ∨
        t-u∈shortResidues q (R*periodLength (oddLengths d))) := by
  classical
  let chunk : ZMod q → Fin K := fun t ↦
    if h : ∃ c : InteriorCatalog d R K, catalogValue d R K q c=t then h.choose.1
    else ⟨0,hK⟩
  have hinj := catalogValue_injective d R K q i₀ hq
  have hchunk (c : InteriorCatalog d R K) : chunk (catalogValue d R K q c)=c.1 := by
    dsimp [chunk]
    split_ifs with h
    · exact congrArg Prod.fst (hinj h.choose_spec)
    · exact (h ⟨c,rfl⟩).elim
  refine ⟨chunk,hchunk,?_,?_,?_⟩
  · intro i t ht
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s,hs⟩ := interior_hit_coordinate d R K q i hq c.1 c.2.1 c.2.2
    refine ⟨(s,c.2.2),?_⟩
    rw [hchunk]
    exact hs
  · intro k
    let T : Finset (ZMod q) := Finset.univ.image (fun c :
      Fin ((R-2)*periodLength (oddLengths d)) × Bool ↦ catalogValue d R K q (k,c))
    have hsub : (Finset.univ.filter (fun t : ZMod q ↦ chunk t=k)) ⊆
        ((Finset.univ : Finset (ZMod q)) \ catalogSet d R K q) ∪ T := by
      intro t ht
      by_cases hg : t∈catalogSet d R K q
      · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hg
        have hk : c.1=k := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and,hchunk] using ht
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨c.2,Finset.mem_univ _,by cases hk; rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hg⟩)
    have hT : T.card≤2*((R-2)*periodLength (oddLengths d)) := by
      apply Finset.card_image_le.trans_eq
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      ring
    calc
      _ ≤ (((Finset.univ : Finset (ZMod q)) \ catalogSet d R K q) ∪ T).card := Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (ZMod q)) \ catalogSet d R K q).card+T.card := Finset.card_union_le _ _
      _ ≤ _ := by
        rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,ZMod.card]
        omega
  · intro t ht u hu htu
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
    have hce : c.1=e.1 := by simpa only [hchunk] using htu
    dsimp [catalogValue]
    rw [hce]
    exact same_chunk_collision d R q i₀ c.2.1.isLt e.2.1.isLt c.2.2 e.2.2

lemma actual_centers_injective (d : Fin r → ℕ) (R K q : ℕ) (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q) (ω : SlotChoices d K) :
    Function.Injective (fun c : Fin K × Fin (R-1) ↦
      signedSite q (ω c.1).2 (siteCenter d R (ω c.1).1 c.1 c.2 i)) := by
  intro c e h
  have hc : (c.2 : ℕ)+1<R := by have := c.2.isLt; omega
  have he : (e.2 : ℕ)+1<R := by have := e.2.isLt; omega
  have hcb := siteCenter_bounds d (R := R) (chunk := (c.1 : ℕ)) (ω c.1).1.isLt hc i
  have heb := siteCenter_bounds d (R := R) (chunk := (e.1 : ℕ)) (ω e.1).1.isLt he i
  have hcB : siteCenter d R (ω c.1).1 c.1 c.2 i≤K*(R*periodLength (oddLengths d)) :=
    hcb.2.le.trans (Nat.mul_le_mul_right _ (by have := c.1.isLt; omega))
  have heB : siteCenter d R (ω e.1).1 e.1 e.2 i≤K*(R*periodLength (oddLengths d)) :=
    heb.2.le.trans (Nat.mul_le_mul_right _ (by have := e.1.isLt; omega))
  have hs := ((signedSite_injective hq (by omega) hcB (by omega) heB _ _).mp h).2
  have hk : c.1=e.1 := by
    apply Fin.ext
    have hh := congrArg (fun n ↦ n/(R*periodLength (oddLengths d))) hs
    simpa only [siteCenter_chunk d (ω c.1).1.isLt hc i,
      siteCenter_chunk d (ω e.1).1.isLt he i] using hh
  have hp : c.2=e.2 := by
    apply Fin.ext
    rw [hk] at hs
    dsimp [siteCenter,slotLeft] at hs
    have hmul : (c.2 : ℕ)*periodLength (oddLengths d)=
        (e.2 : ℕ)*periodLength (oddLengths d) := by omega
    exact Nat.eq_of_mul_eq_mul_right (periodLength_pos d i) hmul
  exact Prod.ext hk hp

attribute [local instance] Classical.propDecidable

lemma slotHit_card (d : Fin r → ℕ) (R K q : ℕ) [NeZero q] (i : Fin r)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q) (ω : SlotChoices d K) :
    (Finset.univ.filter (fun t : ZMod q ↦ slotHit d R K q i ω t)).card=K*(R-1) := by
  classical
  have he : (Finset.univ.filter (fun t : ZMod q ↦ slotHit d R K q i ω t))=
      Finset.univ.image (fun c : Fin K × Fin (R-1) ↦
        signedSite q (ω c.1).2 (siteCenter d R (ω c.1).1 c.1 c.2 i)) := by
    apply Finset.ext
    intro t

    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,Finset.mem_image,slotHit]
    constructor
    · rintro ⟨k,p,h⟩; exact ⟨(k,p),h.symm⟩
    · rintro ⟨⟨k,p⟩,h⟩; exact ⟨k,p,h.symm⟩
  rw [he,Finset.card_image_of_injective _ (actual_centers_injective d R K q i hq ω)]
  simp

end
end AsymptoticallyMinimalLittlewood.Packing

end OAI

end

/-! ## OAI.Analysis.Littlewood.DependentMoments -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uκ uA uJ uY uV uK uΩ uI

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

section ProductMoments
variable {κ : Type uκ} {A : Type uA} {J : Type uJ} {Y : Type uY} [Fintype κ] [DecidableEq κ] [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype J] [Fintype Y] [Nonempty Y]

omit [Nonempty A] in
lemma avg_singleton (a : A) : avg (fun x : A ↦ if x=a then (1 : ℝ) else 0) =
    1/(Fintype.card A : ℝ) := by
  classical
  simp [avg]

lemma avg_independent_selections (c : J → κ) (hc : Function.Injective c) (a : J → A) :
    avg (fun ω : κ → A ↦ ∏ j, if ω (c j)=a j then (1 : ℝ) else 0) =
      (1/(Fintype.card A : ℝ))^(Fintype.card J) := by
  classical
  rw [avg_prod_injective c hc (fun j x ↦ if x=a j then (1 : ℝ) else 0)]
  simp only [avg_singleton,Finset.prod_const,Finset.card_univ]

lemma avg_double_selections (c d : J → κ) (hc : Function.Injective c)
    (hd : Function.Injective d) (hcd : ∀ j l, c j≠d l) (a b : J → A) :
    avg (fun ω : κ → A ↦
      (∏ j, if ω (c j)=a j then (1 : ℝ) else 0)*
      (∏ j, if ω (d j)=b j then (1 : ℝ) else 0)) =
      ((1/(Fintype.card A : ℝ))^(Fintype.card J))^2 := by
  classical
  let c' : J ⊕ J → κ := Sum.elim c d
  let a' : J ⊕ J → A := Sum.elim a b
  have hc' : Function.Injective c' := by
    intro i j hij
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (hc hij)
      | inr j => exact (hcd i j hij).elim
    | inr i => cases j with
      | inl j => exact (hcd j i hij.symm).elim
      | inr j => exact congrArg Sum.inr (hd hij)
  have h := avg_independent_selections c' hc' a'
  calc
    _ = avg (fun ω : κ → A ↦ ∏ j : J ⊕ J, if ω (c' j)=a' j then (1 : ℝ) else 0) := by
      congr 1; funext ω
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [h,Fintype.card_sum,pow_add,pow_two]

lemma avg_fst (F : Y → ℝ) : avg (fun yy : Y × Y ↦ F yy.1)=avg F := by
  calc
    _ = avg (fun y : Y ↦ avg (fun _ : Y ↦ F y)) :=
      avg_prod_type (Ω := Y) (Λ := Y) (fun yy : Y × Y ↦ F yy.1)
    _ = _ := by simp only [avg_const]

lemma avg_snd (F : Y → ℝ) : avg (fun yy : Y × Y ↦ F yy.2)=avg F := by
  calc
    _ = avg (fun _ : Y ↦ avg F) :=
      avg_prod_type (Ω := Y) (Λ := Y) (fun yy : Y × Y ↦ F yy.2)
    _ = _ := avg_const _

omit [Fintype κ] in
lemma bad_pair_avg_bound (c : Y → J → κ) (good : Y → Prop) [DecidablePred good]
    {b d : ℝ}
    (hb : avg (fun y ↦ if good y then (0 : ℝ) else 1)≤b)
    (hd : avg (fun yy : Y × Y ↦ if ∃ j l, c yy.1 j=c yy.2 l then (1 : ℝ) else 0)≤d) :
    avg (fun yy : Y × Y ↦ if good yy.1 ∧ good yy.2 ∧ ∀ j l, c yy.1 j≠c yy.2 l
      then (0 : ℝ) else 1)≤2*b+d := by
  classical
  let good₂ : Y × Y → Prop := fun yy ↦ good yy.1 ∧ good yy.2 ∧ ∀ j l, c yy.1 j≠c yy.2 l
  change avg (fun yy ↦ if good₂ yy then (0 : ℝ) else 1)≤2*b+d
  calc
    _ ≤ avg (fun yy : Y × Y ↦ (if good yy.1 then 0 else 1)+
        (if good yy.2 then 0 else 1)+
        (if ∃ j l, c yy.1 j=c yy.2 l then 1 else 0)) := by
      apply avg_mono
      intro yy
      by_cases h₁ : good yy.1
      · by_cases h₂ : good yy.2
        · by_cases h₃ : ∃ j l, c yy.1 j=c yy.2 l
          · simp only [good₂,h₁,h₂,true_and,ite_true,zero_add]
            split_ifs <;> norm_num
          · have h₄ : ∀ j l, c yy.1 j≠c yy.2 l := by
              intro j l h; exact h₃ ⟨j,l,h⟩
            simp [good₂,h₁,h₂,h₄]
        · simp only [good₂,h₁,h₂,true_and,false_and,ite_false,ite_true,zero_add]
          split_ifs <;> norm_num
      · simp only [good₂,h₁,false_and,ite_false]
        split_ifs <;> norm_num
    _ = 2*avg (fun y ↦ if good y then 0 else 1)+
        avg (fun yy : Y × Y ↦ if ∃ j l, c yy.1 j=c yy.2 l then 1 else 0) := by
      rw [avg_add,avg_add]
      rw [avg_fst (fun y : Y ↦ if good y then (0 : ℝ) else 1),
        avg_snd (fun y : Y ↦ if good y then (0 : ℝ) else 1)]
      ring
    _ ≤ _ := by linarith

/-- A finite dependent-row moment estimate.  Dependence is charged only to
same-chunk collisions; rows on distinct chunks use independent coordinates. -/
lemma selections_variance (f : J → Y → (κ → A) → ℝ)
    (c : Y → J → κ) (a : Y → J → A) (good : Y → Prop)
    [DecidablePred good] {b d : ℝ}
    (hf : ∀ j y ω, 0≤f j y ω ∧ f j y ω≤1)
    (hc : ∀ y, good y → Function.Injective (c y))
    (ha : ∀ y, good y → ∀ j ω,
      f j y ω=(if ω (c y j)=a y j then 1 else 0))
    (hb : avg (fun y ↦ if good y then 0 else 1)≤b)
    (hd : avg (fun yy : Y × Y ↦
      if ∃ j l, c yy.1 j=c yy.2 l then 1 else 0)≤d) :
    avg (fun ω : κ → A ↦
      (avg (fun y ↦ ∏ j, f j y ω)-(1/(Fintype.card A : ℝ))^(Fintype.card J))^2)
        ≤ 3*(2*b+d) := by
  classical
  let p : ℝ := (1/(Fintype.card A : ℝ))^(Fintype.card J)
  let good₂ : Y × Y → Prop := fun yy ↦ good yy.1 ∧ good yy.2 ∧
    ∀ j l, c yy.1 j≠c yy.2 l
  have hb0 : 0≤b := (avg_nonneg (by intro y; split_ifs <;> norm_num)).trans hb
  have hd0 : 0≤d := (avg_nonneg (by intro yy; split_ifs <;> norm_num)).trans hd
  have hp : 0≤p := by dsimp [p]; positivity
  have hp1 : p≤1 := by
    apply pow_le_one₀ (by positivity)
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast Fintype.card_pos (α := A)
  have hfirst (y : Y) (hy : good y) : avg (fun ω ↦ ∏ j, f j y ω)=p := by
    simp_rw [ha y hy]
    exact avg_independent_selections (c y) (hc y hy) (a y)
  have hsecond (yy : Y × Y) (hy : good₂ yy) :
      avg (fun ω ↦ (∏ j, f j yy.1 ω)*(∏ j, f j yy.2 ω))=p^2 := by
    simp_rw [ha yy.1 hy.1,ha yy.2 hy.2.1]
    exact avg_double_selections _ _ (hc _ hy.1) (hc _ hy.2.1) hy.2.2 _ _
  have hbad₂ : avg (fun yy ↦ if good₂ yy then 0 else 1)≤2*b+d :=
    bad_pair_avg_bound c good hb hd
  exact moments_from_good (fun y ω ↦ ∏ j, f j y ω) good good₂ hp hp1
    (fun y ω ↦ ⟨Finset.prod_nonneg (fun j _ ↦ (hf j y ω).1),
      Finset.prod_le_one₀ (fun j _ ↦ (hf j y ω).1) (fun j _ ↦ (hf j y ω).2)⟩)
    hfirst hsecond (by linarith) hbad₂

end ProductMoments
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

lemma avg_finset {V : Type uV} [Fintype V] (S : Finset V) (F : V → ℝ) :
    avg (fun v : S ↦ F v)=(∑ v∈S,F v)/(S.card : ℝ) := by
  simp only [avg,Fintype.card_coe,Finset.sum_coe_sort]

section ConditionalAverage
variable {K : Type uK} {V : Type uV} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma avg_fibers (f : V →ₗ[K] K) (hf : Function.Surjective f) (F : V → ℝ) :
    avg (fun s : K ↦ avg (fun v : fiber f s ↦ F v))=avg F := by
  classical
  have hcard (s : K) : (fiber f s).card=(fiber f 0).card :=
    fiber_card_eq f.toAddMonoidHom hf s 0
  simp_rw [avg_finset (fiber f _) F, hcard]
  dsimp [avg]
  rw [← Finset.sum_div,div_div]
  have he : ((fiber f 0).card : ℝ)*Fintype.card K=Fintype.card V := by
    have h : Fintype.card K*(fiber f (0 : K)).card=Fintype.card V :=
      fiber_card_mul f.toAddMonoidHom hf 0
    exact_mod_cast (by simpa only [Nat.mul_comm] using h)
  rw [he]
  congr 1
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq V] in
lemma avg_fiber_event (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) (s : K) (S : Finset K) :
    avg (fun v : fiber f s ↦ if g v∈S then (1 : ℝ) else 0)=
      (S.card : ℝ)/Fintype.card K := by
  classical
  rw [avg_finset (fiber f s) (fun v ↦ if g v∈S then (1 : ℝ) else 0)]
  simp only [Finset.sum_boole]
  have hc := conditional_card_event f g hfg s S
  rw [hc,Nat.cast_mul]
  have hn := conditional_fiber_count f g hfg s 0
  have hF : 0<(fiber f s).card := by
    apply Finset.card_pos.mpr
    obtain ⟨y,hy⟩ := hfg (s,0)
    refine ⟨y,?_⟩
    exact mem_fiber.mpr (congrArg Prod.fst hy)
  have hK : (Fintype.card K : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF' : ((fiber f s).card : ℝ)≠0 := by positivity
  have hn' : (Fintype.card K : ℝ)*((fiber f s).filter (fun v ↦ g v=0)).card=
      (fiber f s).card := by exact_mod_cast hn
  field_simp
  nlinarith only [hn']

omit [DecidableEq V] in
lemma avg_uniform_event (f : V →ₗ[K] K) (hf : Function.Surjective f) (S : Finset K) :
    avg (fun v : V ↦ if f v∈S then (1 : ℝ) else 0)=
      (S.card : ℝ)/Fintype.card K := by
  rw [← avg_fibers f hf]
  have hh (s : K) : avg (fun v : fiber f s ↦ if f v∈S then (1 : ℝ) else 0)=
      if s∈S then 1 else 0 := by
    have : Nonempty (fiber f s) := (fiber_nonempty f.toAddMonoidHom hf s).coe_sort
    simp_rw [mem_fiber.mp (Subtype.property _)]
    exact avg_const _
  simp_rw [hh]
  simp [avg]

omit [DecidableEq V] in
lemma avg_cross_chunks {κ : Type uκ} [DecidableEq κ]
    (f g h : V →ₗ[K] K) (hfg : Function.Surjective (f.prod g))
    (chunk : K → κ) (s : K) {B : ℝ}
    (hB : ∀ k, ((Finset.univ.filter (fun t : K ↦ chunk t=k)).card : ℝ)≤B) :
    avg (fun yy : fiber f s × fiber f s ↦
      if chunk (g yy.1)=chunk (h yy.2) then (1 : ℝ) else 0) ≤
      B/Fintype.card K := by
  have : Nonempty (fiber f s) := by
    obtain ⟨y,hy⟩ := hfg (s,0)
    exact ⟨⟨y,mem_fiber.mpr (congrArg Prod.fst hy)⟩⟩
  rw [avg_prod_type,avg_comm]
  apply (avg_mono (fun y ↦ ?_)).trans_eq (avg_const _)
  have he := avg_fiber_event f g hfg s (Finset.univ.filter (fun t ↦ chunk t=chunk (h y)))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at he
  rw [he]
  exact div_le_div_of_nonneg_right (hB _) (Nat.cast_nonneg _)

end ConditionalAverage
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

section GoodRows
variable {K : Type uK} {V : Type uV} {J : Type uJ} {κ : Type uκ} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J]

def rowsGood (g : J → V →ₗ[K] K) (G S : Finset K) (y : V) : Prop :=
  (∀ j, g j y∈G) ∧ ∀ j l, j≠l → g j y+g l y∉S ∧ g j y-g l y∉S

noncomputable local instance rowsGoodDecidable (g : J → V →ₗ[K] K) (G S : Finset K) (y : V) :
    Decidable (rowsGood g G S y) := Classical.propDecidable _

omit [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] in
lemma sum_form_surjective (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) : Function.Surjective (f+g) := by
  classical
  intro s
  obtain ⟨v,hv⟩ := hfg (s,0)
  exact ⟨v,by simp [show f v=s from congrArg Prod.fst hv,
    show g v=0 from congrArg Prod.snd hv]⟩

omit [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] in
lemma sub_form_surjective (f g : V →ₗ[K] K)
    (hfg : Function.Surjective (f.prod g)) : Function.Surjective (f-g) := by
  classical
  intro s
  obtain ⟨v,hv⟩ := hfg (s,0)
  exact ⟨v,by simp [show f v=s from congrArg Prod.fst hv,
    show g v=0 from congrArg Prod.snd hv]⟩

omit [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [Fintype J] in
lemma rowsGood_injective (g : J → V →ₗ[K] K) (G S : Finset K) (chunk : K → κ)
    (hchunk : ∀ t∈G, ∀ u∈G, chunk t=chunk u → t+u∈S ∨ t-u∈S)
    {y : V} (hy : rowsGood g G S y) : Function.Injective (fun j ↦ chunk (g j y)) := by
  classical
  intro j l hjl
  by_contra hne
  rcases hchunk _ (hy.1 j) _ (hy.1 l) hjl with h | h
  · exact (hy.2 j l hne).1 h
  · exact (hy.2 j l hne).2 h

omit [Fintype K] [Fintype V] [DecidableEq V] in
lemma rows_bad_indicator (g : J → V →ₗ[K] K) (G S : Finset K) (y : V) :
    (if rowsGood g G S y then (0 : ℝ) else 1) ≤
      (∑ j, if g j y∉G then (1 : ℝ) else 0)+
      ∑ jl : J × J, if jl.1≠jl.2 then
        (if g jl.1 y+g jl.2 y∈S then (1 : ℝ) else 0)+
        (if g jl.1 y-g jl.2 y∈S then 1 else 0) else 0 := by
  classical
  have hnon (P : Prop) : 0≤(if P then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hn₁ : 0≤∑ j, if g j y∉G then (1 : ℝ) else 0 := Finset.sum_nonneg (fun j _ ↦ by split_ifs <;> norm_num)
  have hn₂ : 0≤∑ jl : J × J, if jl.1≠jl.2 then
      (if g jl.1 y+g jl.2 y∈S then (1 : ℝ) else 0)+
      (if g jl.1 y-g jl.2 y∈S then 1 else 0) else 0 := by
    apply Finset.sum_nonneg
    intro jl _
    split_ifs <;> norm_num
  split_ifs with h
  · linarith
  · by_cases hloc : ∀ j, g j y∈G
    · obtain ⟨j,l,hjl,hbad⟩ : ∃ j l, j≠l ∧ ¬(g j y+g l y∉S ∧ g j y-g l y∉S) := by
        have hh : ¬ ∀ j l, j≠l → g j y+g l y∉S ∧ g j y-g l y∉S :=
          fun hh ↦ h ⟨hloc,hh⟩
        obtain ⟨j,hj⟩ := not_forall.mp hh
        obtain ⟨l,hl⟩ := not_forall.mp hj
        obtain ⟨hne,hbad⟩ := Classical.not_imp.mp hl
        exact ⟨j,l,hne,hbad⟩
      have hp : (1 : ℝ)≤(if g j y+g l y∈S then 1 else 0)+
          (if g j y-g l y∈S then 1 else 0) := by
        split_ifs <;> simp_all
      have hs := Finset.single_le_sum (f := fun jl : J × J ↦ if jl.1≠jl.2 then
        (if g jl.1 y+g jl.2 y∈S then (1 : ℝ) else 0)+
        (if g jl.1 y-g jl.2 y∈S then 1 else 0) else 0)
        (fun jl _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (j,l))
      simp only [ite_eq_left hjl] at hs
      linarith
    · obtain ⟨j,hj⟩ := not_forall.mp hloc
      have hs := Finset.single_le_sum (f := fun j ↦ if g j y∉G then (1 : ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j)
      simp only [hj,not_false_eq_true,ite_true] at hs
      linarith

omit [DecidableEq V] in
lemma avg_bad_rows (g : J → V →ₗ[K] K)
    (hg : ∀ j, Function.Surjective (g j))
    (hpair : ∀ j l, j≠l → Function.Surjective ((g j).prod (g l)))
    (G S : Finset K) :
    avg (fun y ↦ if rowsGood g G S y then (0 : ℝ) else 1) ≤
      (Fintype.card J : ℝ)*(Fintype.card K-G.card)/Fintype.card K+
        2*(Fintype.card J : ℝ)^2*S.card/Fintype.card K := by
  classical
  have : Nonempty V := ⟨0⟩
  apply (avg_mono (rows_bad_indicator g G S)).trans
  rw [avg_add,avg_sum,avg_sum]
  have hloc (j : J) : avg (fun y ↦ if g j y∉G then (1 : ℝ) else 0)=
      (Fintype.card K-G.card : ℝ)/Fintype.card K := by
    have he := avg_uniform_event (g j) (hg j) (Finset.univ \ G)
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.card_sdiff,
      Finset.inter_univ,Finset.card_univ] at he
    rw [Nat.cast_sub (Finset.card_le_univ G)] at he
    exact he
  have hpair' (jl : J × J) : avg (fun y ↦ if jl.1≠jl.2 then
      (if g jl.1 y+g jl.2 y∈S then (1 : ℝ) else 0)+
      (if g jl.1 y-g jl.2 y∈S then 1 else 0) else 0) ≤
        2*(S.card : ℝ)/Fintype.card K := by
    by_cases hjl : jl.1≠jl.2
    · simp only [ite_eq_left hjl,avg_add]
      have hs := avg_uniform_event (g jl.1+g jl.2) (sum_form_surjective _ _ (hpair _ _ hjl)) S
      have hd := avg_uniform_event (g jl.1-g jl.2) (sub_form_surjective _ _ (hpair _ _ hjl)) S
      simp only [LinearMap.add_apply,LinearMap.sub_apply] at hs hd
      rw [hs,hd]
      ring_nf
      exact le_refl _
    · simp only [ite_eq_right hjl,avg_const]
      positivity
  simp_rw [hloc]
  apply add_le_add_right (Finset.sum_le_sum (fun jl _ ↦ hpair' jl)) _ |>.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  ring

omit [DecidableEq J] [DecidableEq V] in
lemma avg_cross_rows [DecidableEq κ] (f : V →ₗ[K] K) (g : J → V →ₗ[K] K)
    (hfg : ∀ j, Function.Surjective (f.prod (g j)))
    (hf : Function.Surjective f) (chunk : K → κ) (s : K) {B : ℝ}
    (hB : ∀ k, ((Finset.univ.filter (fun t : K ↦ chunk t=k)).card : ℝ)≤B) :
    avg (fun yy : fiber f s × fiber f s ↦
      if ∃ j l, chunk (g j yy.1)=chunk (g l yy.2) then (1 : ℝ) else 0) ≤
        (Fintype.card J : ℝ)^2*B/Fintype.card K := by
  classical
  have : Nonempty (fiber f s) := (fiber_nonempty f.toAddMonoidHom hf s).coe_sort
  calc
    _ = avg (fun yy : fiber f s × fiber f s ↦
        if ∃ jl∈(Finset.univ : Finset (J × J)), chunk (g jl.1 yy.1)=chunk (g jl.2 yy.2)
        then (1 : ℝ) else 0) := by simp
    _ ≤ ∑ jl : J × J, avg (fun yy : fiber f s × fiber f s ↦
        if chunk (g jl.1 yy.1)=chunk (g jl.2 yy.2) then (1 : ℝ) else 0) := avg_bad_union _ _
    _ ≤ ∑ _jl : J × J, B/Fintype.card K := Finset.sum_le_sum (fun jl _ ↦
      avg_cross_chunks f (g jl.1) (g jl.2) (hfg jl.1) chunk s hB)
    _ = _ := by simp [Fintype.card_prod,pow_two]; ring

end GoodRows
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

section AveragedVariance
variable {K : Type uK} {V : Type uV} {J : Type uJ} {κ : Type uκ} {A : Type uA} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Nonempty A] [DecidableEq A]

omit [DecidableEq V] in
/-- Averaging over the anchored coordinate removes even the exceptional
centers. This quantitative statement is used before pruning the slot graph. -/
lemma averaged_density_variance (f : V →ₗ[K] K) (g : J → V →ₗ[K] K)
    (hf : Function.Surjective f)
    (hg : ∀ j, Function.Surjective (g j))
    (hfg : ∀ j, Function.Surjective (f.prod (g j)))
    (hpair : ∀ j l, j≠l → Function.Surjective ((g j).prod (g l)))
    (G S : Finset K) (chunk : K → κ)
    (hchunk : ∀ t∈G, ∀ u∈G, chunk t=chunk u → t+u∈S ∨ t-u∈S)
    (hit : J → K → (κ → A) → Prop) [∀ j t ω, Decidable (hit j t ω)]
    (hhit : ∀ j t, t∈G → ∃ a : A, ∀ ω, hit j t ω ↔ ω (chunk t)=a)
    {B : ℝ} (hB : ∀ k, ((Finset.univ.filter (fun t : K ↦ chunk t=k)).card : ℝ)≤B) :
    avg (fun ω : κ → A ↦ avg (fun s : K ↦
      (avg (fun y : fiber f s ↦ ∏ j, if hit j (g j y) ω then (1 : ℝ) else 0)-
        (1/(Fintype.card A : ℝ))^(Fintype.card J))^2)) ≤
      3*(2*((Fintype.card J : ℝ)*(Fintype.card K-G.card)/Fintype.card K+
          2*(Fintype.card J : ℝ)^2*S.card/Fintype.card K)+
        (Fintype.card J : ℝ)^2*B/Fintype.card K) := by
  classical
  have ha : ∀ j t, ∃ a : A, t∈G → ∀ ω, hit j t ω ↔ ω (chunk t)=a := by
    intro j t
    by_cases ht : t∈G
    · obtain ⟨a,ha⟩ := hhit j t ht
      exact ⟨a,fun _ ↦ ha⟩
    · exact ⟨Classical.arbitrary A,fun h ↦ (ht h).elim⟩
  choose a ha using ha
  have hs (s : K) :
      avg (fun ω : κ → A ↦
        (avg (fun y : fiber f s ↦ ∏ j, if hit j (g j y) ω then (1 : ℝ) else 0)-
          (1/(Fintype.card A : ℝ))^(Fintype.card J))^2) ≤
        3*(2*avg (fun y : fiber f s ↦ if rowsGood g G S y then (0 : ℝ) else 1)+
          (Fintype.card J : ℝ)^2*B/Fintype.card K) := by
    have : Nonempty (fiber f s) := (fiber_nonempty f.toAddMonoidHom hf s).coe_sort
    apply selections_variance
      (fun j (y : fiber f s) ω ↦ if hit j (g j y) ω then (1 : ℝ) else 0)
      (fun y j ↦ chunk (g j y)) (fun y j ↦ a j (g j y))
      (fun y ↦ rowsGood g G S y)
    · intro j y ω; split_ifs <;> norm_num
    · intro y hy; exact rowsGood_injective g G S chunk hchunk hy
    · intro y hy j ω
      simp only [ha j (g j y) (hy.1 j) ω]
    · exact le_refl _
    · exact avg_cross_rows f g hfg hf chunk s hB
  rw [avg_comm]
  apply (avg_mono hs).trans
  have he := avg_fibers f hf (fun y ↦ if rowsGood g G S y then (0 : ℝ) else 1)
  rw [avg_const_mul,avg_add,avg_const_mul,avg_const,he]
  have hb := avg_bad_rows g hg hpair G S
  linarith

end AveragedVariance
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

lemma exists_few_bad_centers_total {Ω : Type uΩ} {I : Type uI} [Fintype Ω] [Nonempty Ω]
    [Fintype I] (Z : I → Ω → ℝ) (p : ℝ) {t a : ℝ} (ht : 0<t)
    (hZ : (∑ i, avg (fun ω ↦ (Z i ω-p)^2))≤a) :
    ∃ ω, ((Finset.univ.filter (fun i ↦ t≤|Z i ω-p|)).card : ℝ) ≤ a/t^2 := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ i : I, if t≤|Z i ω-p| then 1 else 0
  obtain ⟨ω,hω⟩ := exists_le_avg W
  refine ⟨ω,?_⟩
  have he : ((Finset.univ.filter (fun i ↦ t≤|Z i ω-p|)).card : ℝ)=W ω := by
    simp [W,Finset.sum_boole]
  rw [he]
  apply hω.trans
  dsimp [W]
  rw [avg_sum]
  calc
    _ ≤ ∑ i, avg (fun ω ↦ (Z i ω-p)^2)/t^2 :=
      Finset.sum_le_sum (fun i _ ↦ avg_chebyshev p ht)
    _ = (∑ i, avg (fun ω ↦ (Z i ω-p)^2))/t^2 := (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hZ (sq_nonneg _)

lemma exists_few_bad_centers_averaged {Ω : Type uΩ} {I : Type uI} {K : Type uK} [Fintype Ω] [Nonempty Ω]
    [Fintype I] [Fintype K] [Nonempty K] (Z : I → K → Ω → ℝ)
    (p : ℝ) {t a : ℝ} (ht : 0<t)
    (hZ : ∀ i, avg (fun ω ↦ avg (fun s ↦ (Z i s ω-p)^2))≤a) :
    ∃ ω, ((Finset.univ.filter (fun v : I × K ↦ t≤|Z v.1 v.2 ω-p|)).card : ℝ) ≤
      Fintype.card I*Fintype.card K*a/t^2 := by
  classical
  apply exists_few_bad_centers_total (Ω := Ω) (I := I × K)
    (fun (v : I × K) (ω : Ω) ↦ Z v.1 v.2 ω) p (a := Fintype.card I*Fintype.card K*a) ht
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : I, (Fintype.card K : ℝ)*a := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hZ i
      rw [avg_comm,avg] at hi
      have hcard : (0 : ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
      simpa only [mul_comm a] using ((div_le_iff₀ hcard).mp hi)
    _ = _ := by simp; ring

end
end AsymptoticallyMinimalLittlewood.Packing

end OAI

end

/-! ## OAI.Analysis.Littlewood.SlotGraph -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uI uK uV uJ

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset
open Nibble
section SlotGraph
variable {I : Type uI} {K : Type uK} {V : Type uV} [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]

def slotVertices (hit : I → K → Prop) [∀ i t, Decidable (hit i t)] : Finset (I × K) :=
  Finset.univ.filter (fun v ↦ hit v.1 v.2)

def slotEdges (g : I → V →ₗ[K] K) (hit : I → K → Prop) [∀ i t, Decidable (hit i t)] : Finset V :=
  Finset.univ.filter (fun y ↦ ∀ i, hit i (g i y))

def slotSupport (g : I → V →ₗ[K] K) (y : V) : Finset (I × K) :=
  Finset.univ.image (fun i ↦ (i,g i y))

omit [Fintype K] [Fintype V] [DecidableEq V] in
@[simp] lemma mem_slotSupport (g : I → V →ₗ[K] K) (y : V) (i : I) (t : K) :
    (i,t)∈slotSupport g y ↔ g i y=t := by
  simp [slotSupport,Prod.ext_iff]

omit [Fintype K] [Fintype V] [DecidableEq V] in
lemma slotSupport_card (g : I → V →ₗ[K] K) (y : V) :
    (slotSupport g y).card=Fintype.card I := by
  rw [slotSupport,Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro i j h; exact congrArg Prod.fst h

omit [DecidableEq V] in
lemma slotSupport_subset (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] {y : V} (hy : y∈slotEdges g hit) :
    slotSupport g y⊆slotVertices hit := by
  intro v hv
  rcases v with ⟨i,t⟩
  obtain rfl := mem_slotSupport g y i t |>.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2 i⟩

omit [DecidableEq I] [Field K] [DecidableEq K] in
lemma slotVertices_card (hit : I → K → Prop) [∀ i t, Decidable (hit i t)] :
    (slotVertices hit).card=∑ i, (Finset.univ.filter (hit i)).card := by
  classical
  simp only [slotVertices,Finset.card_filter,Fintype.sum_prod_type]

omit [Fintype K] [DecidableEq V] in
lemma slot_degree_fiber (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (i : I) (s : K) (hs : hit i s) :
    incident (slotEdges g hit) (slotSupport g) (i,s)=
      (fiber (g i) s).filter (fun y ↦ ∀ j : {j : I // j≠i}, hit j (g j y)) := by
  classical
  apply Finset.ext
  intro y
  simp only [mem_incident,slotEdges,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_slotSupport,mem_fiber]
  constructor
  · rintro ⟨hy,hys⟩; exact ⟨hys,fun j ↦ hy j⟩
  · rintro ⟨hys,hy⟩
    refine ⟨?_,hys⟩
    intro j
    by_cases hj : j=i
    · subst j; simpa [hys] using hs
    · exact hy ⟨j,hj⟩

omit [Fintype K] in
lemma slot_codegree_subset (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (i j : I) (s t : K) :
    incident (slotEdges g hit) (slotSupport g) (i,s) ∩
      incident (slotEdges g hit) (slotSupport g) (j,t) ⊆
        (fiber (g i) s).filter (fun y ↦ g j y=t) := by
  intro y hy
  obtain ⟨hyi,hyj⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_filter.mpr ⟨mem_fiber.mpr (mem_slotSupport _ _ _ _ |>.mp
    (mem_incident _ _ _ _ |>.mp hyi).2),mem_slotSupport _ _ _ _ |>.mp
    (mem_incident _ _ _ _ |>.mp hyj).2⟩

omit [Fintype K] [DecidableEq V] in
lemma slot_same_row_disjoint (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (i : I) {s t : K} (hst : s≠t) :
    Disjoint (incident (slotEdges g hit) (slotSupport g) (i,s))
      (incident (slotEdges g hit) (slotSupport g) (i,t)) := by
  apply Finset.disjoint_left.mpr
  intro y hys hyt
  exact hst ((mem_slotSupport _ _ _ _ |>.mp (mem_incident _ _ _ _ |>.mp hys).2).symm.trans
    (mem_slotSupport _ _ _ _ |>.mp (mem_incident _ _ _ _ |>.mp hyt).2))

lemma slot_codegree (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)]
    (hg : ∀ i, Function.Surjective (g i))
    (hpair : ∀ i j, i≠j → Function.Surjective ((g i).prod (g j)))
    (v w : I × K) (hvw : v≠w) :
    ((incident (slotEdges g hit) (slotSupport g) v ∩
      incident (slotEdges g hit) (slotSupport g) w).card : ℝ) ≤
        Fintype.card V/(Fintype.card K : ℝ)^2 := by
  rcases v with ⟨i,s⟩
  rcases w with ⟨j,t⟩
  by_cases hij : i=j
  · subst j
    have hst : s≠t := fun h ↦ hvw (Prod.ext rfl h)
    rw [Finset.disjoint_iff_inter_eq_empty.mp (slot_same_row_disjoint g hit i hst)]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity
  · have hcard := Finset.card_le_card (slot_codegree_subset g hit i j s t)
    have hcount := conditional_fiber_count (g i) (g j) (hpair i j hij) s t
    have htotal := fiber_card_mul (g i).toAddMonoidHom (hg i) s
    have hq : (0 : ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    apply (Nat.cast_le.mpr hcard : (_ : ℝ)≤_).trans_eq
    apply (eq_div_iff (ne_of_gt (sq_pos_of_pos hq))).mpr
    have hc : (Fintype.card K : ℝ)*((fiber (g i) s).filter (fun y ↦ g j y=t)).card=
        (fiber (g i) s).card := by exact_mod_cast hcount
    have ht : (Fintype.card K : ℝ)*(fiber (g i) s).card=Fintype.card V := by exact_mod_cast htotal
    nlinarith

lemma prod_indicator_eq {J : Type uJ} [Fintype J] (P : J → Prop) [DecidablePred P] :
    (∏ j, if P j then (1 : ℝ) else 0) = if ∀ j, P j then 1 else 0 := by
  classical
  by_cases h : ∀ j, P j
  · simp [h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right hj

def slotDensity (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (i : I) (s : K) : ℝ :=
  avg (fun y : fiber (g i) s ↦ ∏ j : {j : I // j≠i}, if hit j (g j y) then (1 : ℝ) else 0)

omit [Fintype K] [DecidableEq V] in
lemma slotDensity_eq (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (i : I) (s : K) :
    slotDensity g hit i s=
      (((fiber (g i) s).filter (fun y ↦ ∀ j : {j : I // j≠i}, hit j (g j y))).card : ℝ)/
        (fiber (g i) s).card := by
  classical
  simp only [slotDensity,prod_indicator_eq,avg,Fintype.card_coe]
  rw [Finset.sum_boole, Finset.univ_eq_attach,
    Finset.filter_attach (fun y : V ↦ ∀ j : {j : I // j≠i}, hit j (g j y)),
    Finset.card_map, Finset.card_attach]

omit [DecidableEq V] in
lemma slot_degree_density (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (hg : ∀ i, Function.Surjective (g i))
    (i : I) (s : K) (hs : hit i s) :
    ((incident (slotEdges g hit) (slotSupport g) (i,s)).card : ℝ)=
      (Fintype.card V/(Fintype.card K : ℝ))*slotDensity g hit i s := by
  rw [slot_degree_fiber g hit i s hs,slotDensity_eq]
  have hc : (Fintype.card K : ℝ)*(fiber (g i) s).card = Fintype.card V :=
    by exact_mod_cast (fiber_card_mul (g i).toAddMonoidHom (hg i) s)
  have hF : (0 : ℝ)<(fiber (g i) s).card := by
    exact_mod_cast (fiber_nonempty (g i).toAddMonoidHom (hg i) s).card_pos
  have hq : (0 : ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [← hc,mul_div_cancel_left₀ _ hq.ne']
  exact (mul_div_cancel₀ _ hF.ne').symm

omit [DecidableEq V] in
lemma slot_degree_near (g : I → V →ₗ[K] K) (hit : I → K → Prop)
    [∀ i t, Decidable (hit i t)] (hg : ∀ i, Function.Surjective (g i))
    (i : I) (s : K) (hs : hit i s) {p e : ℝ}
    (hne : |slotDensity g hit i s-p|≤e*p) :
    |((incident (slotEdges g hit) (slotSupport g) (i,s)).card : ℝ)-
      (Fintype.card V/(Fintype.card K : ℝ))*p| ≤
        e*((Fintype.card V/(Fintype.card K : ℝ))*p) := by
  rw [slot_degree_density g hit hg i s hs,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ)≤Fintype.card V/(Fintype.card K : ℝ))]
  have h := mul_le_mul_of_nonneg_left hne (by positivity : (0 : ℝ)≤Fintype.card V/(Fintype.card K : ℝ))
  nlinarith only [h]

end SlotGraph
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset Nibble
section RandomMatching
variable {I : Type} [Fintype I] [DecidableEq I]

lemma random_slot_matching (hr : 1≤Fintype.card I) {K₀ η : ℝ}
    (hK₀ : 0≤K₀) (hη : 0<η) (hη₁ : η≤1) :
    ∃ e T : ℝ, 0<e ∧ 0<T ∧
    ∀ {K V Ω : Type} [Field K] [Fintype K] [DecidableEq K]
      [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω],
    ∀ (g : I → V →ₗ[K] K) (hit : I → K → Ω → Prop)
      [∀ i s ω, Decidable (hit i s ω)] (p a b n : ℝ),
      (∀ i, Function.Surjective (g i)) →
      (∀ i j, i≠j → Function.Surjective ((g i).prod (g j))) →
      0<p → 0≤b →
      (∀ i, avg (fun ω ↦ avg (fun s ↦ (slotDensity g (fun j t ↦ hit j t ω) i s-p)^2))≤a) →
      Fintype.card I*Fintype.card K*a/(e*p/2)^2≤b →
      (∀ ω, ((slotVertices (fun i t ↦ hit i t ω)).card : ℝ)=n) →
      T≤(Fintype.card V/(Fintype.card K : ℝ))*p → T≤n-b →
      Fintype.card V/(Fintype.card K : ℝ)^2≤e*((Fintype.card V/(Fintype.card K : ℝ))*p) →
      n*(Fintype.card V/(Fintype.card K : ℝ)^2)≤K₀*((Fintype.card V/(Fintype.card K : ℝ))*p) →
      b*(Fintype.card V/(Fintype.card K : ℝ)^2)≤e*((Fintype.card V/(Fintype.card K : ℝ))*p)/2 →
      ∃ ω, ∃ M⊆slotEdges g (fun i t ↦ hit i t ω),
        (M : Set V).Pairwise (fun y z ↦ Disjoint (slotSupport g y) (slotSupport g z)) ∧
        (1-η)*(n-b)≤Fintype.card I*(M.card : ℝ) := by
  classical
  obtain ⟨e,T,he,hT,hmatch⟩ := matching_after_pruning
    (Fintype.card I) hr hK₀ hη
  refine ⟨e,T,he,hT,?_⟩
  intro K V Ω instK instFK instDK instV instMV instFV instDV instFΩ instNΩ g hit inst p a b n hg hpair hp hb hvar hbad hn hD hsize hCe hcode hsmall
  obtain ⟨ω,hω⟩ := exists_few_bad_centers_averaged
    (fun i s ω ↦ slotDensity g (fun j t ↦ hit j t ω) i s) p
    (show 0<e*p/2 by positivity) hvar
  let U := slotVertices (fun i t ↦ hit i t ω)
  let B := U.filter (fun v ↦ e*p/2≤|slotDensity g (fun j t ↦ hit j t ω) v.1 v.2-p|)
  have hBU : B⊆U := Finset.filter_subset _ _
  have hB : (B.card : ℝ)≤b := by
    apply le_trans _ (hω.trans hbad)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  have hnB : n-b≤((U\B).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hBU, Nat.cast_sub (Finset.card_le_card hBU)]
    dsimp [U]
    rw [hn ω]
    linarith
  have hC : (0 : ℝ)≤Fintype.card V/(Fintype.card K : ℝ)^2 := by positivity
  obtain ⟨M,hM,hdis,hMsize⟩ := hmatch U B (slotEdges g (fun i t ↦ hit i t ω))
    (slotSupport g) ((Fintype.card V/(Fintype.card K : ℝ))*p)
    (Fintype.card V/(Fintype.card K : ℝ)^2) hBU hD (hsize.trans hnB) hC hCe
    (by simpa only [U,hn ω] using hcode)
    ((mul_le_mul_of_nonneg_right hB hC).trans hsmall)
    (fun y hy ↦ slotSupport_subset g _ hy)
    (fun y _ ↦ slotSupport_card g y) (by
      rintro ⟨i,s⟩ hv
      obtain ⟨hvU,hvB⟩ := Finset.mem_sdiff.mp hv
      have hh : hit i s ω := (Finset.mem_filter.mp hvU).2
      have hne : |slotDensity g (fun j t ↦ hit j t ω) i s-p|<e*p/2 := by
        exact lt_of_not_ge (fun h ↦ hvB (Finset.mem_filter.mpr ⟨hvU,h⟩))
      have h := slot_degree_near g (fun j t ↦ hit j t ω) hg i s hh
        (e := e/2) (p := p) (by nlinarith only [hne])
      convert h using 1 ; ring) (by
      rintro ⟨i,s⟩ _ ⟨j,t⟩ _ hne
      exact slot_codegree g (fun a u ↦ hit a u ω) hg hpair (i,s) (j,t) hne)
  exact ⟨ω,M,hM,hdis,(mul_le_mul_of_nonneg_left hnB (sub_nonneg.mpr hη₁)).trans hMsize⟩
end RandomMatching
end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset Nibble
attribute [local instance] Classical.propDecidable

lemma concrete_slot_variance {r q : ℕ} [Fact q.Prime] (d : Fin r → ℕ)
    (R K : ℕ) (i₀ : Fin r) (hK : 0<K)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q)
    {V : Type uV} [AddCommGroup V] [Module (ZMod q) V] [Fintype V] [DecidableEq V]
    (g : Fin r → V →ₗ[ZMod q] ZMod q)
    (hg : ∀ i, Function.Surjective (g i))
    (hpair : ∀ i j, i≠j → Function.Surjective ((g i).prod (g j))) (i : Fin r) :
    avg (fun ω : SlotChoices d K ↦ avg (fun s : ZMod q ↦
      (slotDensity g (fun j t ↦ slotHit d R K q j ω t) i s-
        (1/(2*periodLength (oddLengths d) : ℝ))^(r-1))^2)) ≤
      3*(2*((r-1 : ℕ)*(q-(catalogSet d R K q).card : ℝ)/q+
          2*((r-1 : ℕ) : ℝ)^2*(shortResidues q (R*periodLength (oddLengths d))).card/q)+
        ((r-1 : ℕ) : ℝ)^2*
          (((q-(catalogSet d R K q).card+2*((R-2)*periodLength (oddLengths d))) : ℕ) : ℝ)/q) := by
  have hL := periodLength_pos d i₀
  have : Nonempty (Fin (periodLength (oddLengths d))) := ⟨⟨0,hL⟩⟩
  obtain ⟨chunk,hchunk,hhit,hB,hcollision⟩ := catalog_chunk_system d R K q i₀ hK hq
  have h := averaged_density_variance (g i)
    (fun j : {j : Fin r // j≠i} ↦ g j) (hg i) (fun j ↦ hg j)
    (fun j ↦ hpair i j (Ne.symm j.2))
    (fun j l hjl ↦ hpair j l (fun h ↦ hjl (Subtype.ext h)))
    (catalogSet d R K q) (shortResidues q (R*periodLength (oddLengths d))) chunk hcollision
    (fun j t ω ↦ slotHit d R K q j ω t) (fun j ↦ hhit j)
    (B := (((q-(catalogSet d R K q).card+2*((R-2)*periodLength (oddLengths d))) : ℕ) : ℝ))
    (fun k ↦ by exact_mod_cast hB k)
  have hc : Fintype.card {j : Fin r // j≠i}=r-1 := by
    simp [Fintype.card_subtype_compl]
  convert h using 1 <;>
    simp only [slotDensity, hc, Fintype.card_prod, Fintype.card_fin,Fintype.card_bool,ZMod.card,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm (periodLength (oddLengths d) : ℝ) 2]

lemma concrete_slot_vertices_card {r q : ℕ} [Fact q.Prime] (d : Fin r → ℕ)
    (R K : ℕ) (hq : 2*(K*(R*periodLength (oddLengths d)))<q) (ω : SlotChoices d K) :
    (slotVertices (fun i t ↦ slotHit d R K q i ω t)).card=r*K*(R-1) := by
  rw [slotVertices_card]
  simp only [slotHit_card d R K q _ hq ω,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul, Nat.cast_id]
  ring

end
end AsymptoticallyMinimalLittlewood.Packing

end OAI

end

/-! ## OAI.Analysis.Littlewood.SlotParameters -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uV

/-! Parameter choices for the concrete signed-slot packing. The chunk
length is chosen first and remains fixed while the prime modulus grows. -/
namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open Filter Topology
open scoped BigOperators

def chunkCount (B q : ℕ) : ℕ := (q-1)/B

lemma chunkCount_bounds {B q : ℕ} (hB : 0<B) (hq : 0<q) :
    B*chunkCount B q<q ∧ q≤B*(chunkCount B q+1) := by
  have hm := Nat.mod_lt (q-1) hB
  have he := Nat.mod_add_div (q-1) B
  dsimp [chunkCount]
  constructor
  · have hd := Nat.mul_div_le (q-1) B
    omega
  · nlinarith only [hm,he,show q-1+1=q by omega]

lemma chunkCount_pos {B q : ℕ} (hB : 0<B) (hq : B<q) : 0<chunkCount B q := by
  exact Nat.div_pos (by omega) hB

lemma chunkCount_ratio_error {B q : ℕ} (hB : 0<B) (hq : 0<q) :
    |(chunkCount B q : ℝ)/q-1/(B : ℝ)|≤1/(q : ℝ) := by
  obtain ⟨hlo,hhi⟩ := chunkCount_bounds hB hq
  have hB' : (0 : ℝ)<B := by exact_mod_cast hB
  have hq' : (0 : ℝ)<q := by exact_mod_cast hq
  have hlo' : (B : ℝ)*chunkCount B q≤q := by exact_mod_cast hlo.le
  have hhi' : (q : ℝ)≤B*(chunkCount B q+1) := by exact_mod_cast hhi
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_of_pos_right (mul_pos hB' hq')).mp
    field_simp
    nlinarith only [hhi']
  · apply (mul_le_mul_iff_of_pos_right (mul_pos hB' hq')).mp
    field_simp
    nlinarith only [hlo']

lemma chunkCount_ratio_tendsto {B : ℕ} (hB : 0<B) :
    Tendsto (fun q : ℕ ↦ (chunkCount B q : ℝ)/q) atTop (𝓝 (1/(B : ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall (fun q ↦ norm_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
    simpa only [Real.norm_eq_abs] using chunkCount_ratio_error hB hq
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

def packingAV (r L R q : ℕ) : ℝ :=
  let k := (chunkCount (2*R*L) q : ℝ)/(q : ℝ)
  let u := 1/(q : ℝ)
  3*(2*(((r-1 : ℕ) : ℝ)*(1-2*((R : ℝ)-2)*L*k)+
    2*((r-1 : ℕ) : ℝ)^2*(2*(R : ℝ)*L+1)*u)+
    ((r-1 : ℕ) : ℝ)^2*(1-2*((R : ℝ)-2)*L*k+2*((R : ℝ)-2)*L*u))

def packingNV (r L R q : ℕ) : ℝ :=
  (r : ℝ)*((R : ℝ)-1)*((chunkCount (2*R*L) q : ℝ)/(q : ℝ))

def packingALimit (r R : ℕ) : ℝ :=
  6*(2*((r-1 : ℕ) : ℝ)+((r-1 : ℕ) : ℝ)^2)/(R : ℝ)

def packingNLimit (r L R : ℕ) : ℝ :=
  (r : ℝ)*(1-1/(R : ℝ))/(2*(L : ℝ))

lemma packingAV_tendsto {r L R : ℕ} (hL : 0<L) (hR : 0<R) :
    Tendsto (packingAV r L R) atTop (𝓝 (packingALimit r R)) := by
  have hk := chunkCount_ratio_tendsto (show 0<2*R*L by positivity)
  have hq : Tendsto (fun q : ℕ ↦ 1/(q : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let a := ((r-1 : ℕ) : ℝ)
  let c := 2*((R : ℝ)-2)*L
  have hb := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hk.const_mul c)
  have ht := (((hb.const_mul a).add (hq.const_mul (2*a^2*(2*(R : ℝ)*L+1)))).const_mul 2 |>.add
    ((hb.add (hq.const_mul c)).const_mul (a^2))).const_mul 3
  have he : 3*(2*(a*(1-c*(1/((2*R*L : ℕ) : ℝ)))+
      2*a^2*(2*(R : ℝ)*L+1)*0)+a^2*(1-c*(1/((2*R*L : ℕ) : ℝ))+c*0)) =
      packingALimit r R := by
    dsimp [a,c,packingALimit]
    have hRn : (R : ℝ)≠0 := by exact_mod_cast hR.ne'
    have hLn : (L : ℝ)≠0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
    ring
  rw [he] at ht
  exact ht

lemma packingNV_tendsto {r L R : ℕ} (hL : 0<L) (hR : 0<R) :
    Tendsto (packingNV r L R) atTop (𝓝 (packingNLimit r L R)) := by
  have hk := chunkCount_ratio_tendsto (show 0<2*R*L by positivity)
  have ht := hk.const_mul ((r : ℝ)*((R : ℝ)-1))
  have he : (r : ℝ)*((R : ℝ)-1)*(1/((2*R*L : ℕ) : ℝ))=packingNLimit r L R := by
    dsimp [packingNLimit]
    have hRn : (R : ℝ)≠0 := by exact_mod_cast hR.ne'
    have hLn : (L : ℝ)≠0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp

  rw [he] at ht
  exact ht

lemma packingALimit_tendsto (r : ℕ) :
    Tendsto (packingALimit r) atTop (𝓝 (0 : ℝ)) := by
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma packingNLimit_tendsto (r L : ℕ) :
    Tendsto (packingNLimit r L) atTop (𝓝 ((r : ℝ)/(2*L))) := by
  have hq : Tendsto (fun R : ℕ ↦ 1/(R : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold packingNLimit
  simpa only [sub_zero, mul_one] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).const_mul (r : ℝ)).div_const (2*L)

def packingBV (r L R : ℕ) (e p : ℝ) (q : ℕ) : ℝ :=
  (r : ℝ)*max (packingAV r L R q) 0/(e*p/2)^2

def packingBLimit (r R : ℕ) (e p : ℝ) : ℝ :=
  (r : ℝ)*packingALimit r R/(e*p/2)^2

lemma packingBV_nonneg (r L R q : ℕ) (e p : ℝ) :
    0≤packingBV r L R e p q := by
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (sq_nonneg _)

lemma packingBV_tendsto {r L R : ℕ} (hL : 0<L) (hR : 0<R) (e p : ℝ) :
    Tendsto (packingBV r L R e p) atTop (𝓝 (packingBLimit r R e p)) := by
  have hA : 0≤packingALimit r R := by unfold packingALimit; positivity
  have h := (((packingAV_tendsto (r := r) hL hR).max
    (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (r : ℝ)).div_const ((e*p/2)^2)
  unfold packingBV packingBLimit
  simpa only [max_eq_left hA] using h

lemma packingBLimit_tendsto (r : ℕ) (e p : ℝ) :
    Tendsto (fun R ↦ packingBLimit r R e p) atTop (𝓝 (0 : ℝ)) := by
  have h := ((packingALimit_tendsto r).const_mul (r : ℝ)).div_const ((e*p/2)^2)
  unfold packingBLimit
  simpa only [mul_zero,zero_div] using h

lemma packing_choose_R {r L : ℕ} (hr : 0<r) (hL : 0<L)
    {e p η t : ℝ} (he : 0<e) (hp : 0<p)
    (hmargin : (r : ℝ)*t<(1-η)*((r : ℝ)/(2*L))) :
    ∃ R : ℕ, 3≤R ∧
      packingBLimit r R e p<e*p/2 ∧
      0<packingNLimit r L R-packingBLimit r R e p ∧
      packingNLimit r L R<(r : ℝ) ∧
      (r : ℝ)*t<(1-η)*(packingNLimit r L R-packingBLimit r R e p) := by
  have hNpos : (0 : ℝ)<(r : ℝ)/(2*L) := by positivity
  have hNlt : (r : ℝ)/(2*L)<r := by
    have hl : (1 : ℝ)≤L := by exact_mod_cast hL
    have hr' : (0 : ℝ)<r := by exact_mod_cast hr
    apply (div_lt_iff₀ (by positivity : (0 : ℝ)<2*L)).mpr
    nlinarith
  have hN := packingNLimit_tendsto r L
  have hB := packingBLimit_tendsto r e p
  have hS := hN.sub hB
  have hSp : Tendsto (fun R ↦ packingNLimit r L R-packingBLimit r R e p) atTop
      (𝓝 ((r : ℝ)/(2*L))) := by simpa using hS
  have hev : ∀ᶠ R : ℕ in atTop, 3≤R ∧
      packingBLimit r R e p<e*p/2 ∧
      0<packingNLimit r L R-packingBLimit r R e p ∧
      packingNLimit r L R<(r : ℝ) ∧
      (r : ℝ)*t<(1-η)*(packingNLimit r L R-packingBLimit r R e p) := by
    filter_upwards [eventually_ge_atTop 3,
      hB.eventually (gt_mem_nhds (show (0 : ℝ)<e*p/2 by positivity)),
      hSp.eventually (lt_mem_nhds hNpos),hN.eventually (gt_mem_nhds hNlt),
      (hSp.const_mul (1-η)).eventually (lt_mem_nhds hmargin)] with R hR h1 h2 h3 h4
    exact ⟨hR,h1,h2,h3,h4⟩
  exact hev.exists

lemma packing_eventual_parameters {r L R : ℕ} (hL : 0<L) (hR : 0<R)
    {e p η t T : ℝ} (he : 0<e) (hp : 0<p)
    (hB : packingBLimit r R e p<e*p/2)
    (hS : 0<packingNLimit r L R-packingBLimit r R e p)
    (hN : packingNLimit r L R<(r : ℝ))
    (hM : (r : ℝ)*t<(1-η)*(packingNLimit r L R-packingBLimit r R e p)) :
    ∀ᶠ q : ℕ in atTop,
      1/(q : ℝ)≤e*p ∧ T/(q : ℝ)≤p ∧
      T/(q : ℝ)≤packingNV r L R q-packingBV r L R e p q ∧
      packingBV r L R e p q≤e*p/2 ∧ packingNV r L R q≤(r : ℝ) ∧
      (r : ℝ)*t<(1-η)*(packingNV r L R q-packingBV r L R e p q) := by
  have hNt := packingNV_tendsto (r := r) hL hR
  have hBt := packingBV_tendsto (r := r) hL hR e p
  have hSt := hNt.sub hBt
  have hq : Tendsto (fun q : ℕ ↦ 1/(q : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun q : ℕ ↦ T/(q : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hq.eventually (gt_mem_nhds (mul_pos he hp)),
    hT.eventually (gt_mem_nhds hp),hT.eventually_lt hSt hS,
    hBt.eventually (gt_mem_nhds hB),hNt.eventually (gt_mem_nhds hN),
    (hSt.const_mul (1-η)).eventually (lt_mem_nhds hM)] with q h1 h2 h3 h4 h5 h6
  exact ⟨h1.le,h2.le,h3.le,h4.le,h5.le,h6⟩

end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset Nibble Filter Topology
attribute [local instance] Classical.propDecidable

lemma concrete_slot_variance_le_av {r q : ℕ} [Fact q.Prime]
    (d : Fin r → ℕ) (R : ℕ) (i₀ : Fin r) (hR : 2≤R)
    (hq' : 2*R*periodLength (oddLengths d)<q)
    {V : Type uV} [AddCommGroup V] [Module (ZMod q) V] [Fintype V] [DecidableEq V]
    (g : Fin r → V →ₗ[ZMod q] ZMod q)
    (hg : ∀ i, Function.Surjective (g i))
    (hpair : ∀ i j, i≠j → Function.Surjective ((g i).prod (g j))) (i : Fin r) :
    let K := chunkCount (2*R*periodLength (oddLengths d)) q
    avg (fun ω : SlotChoices d K ↦ avg (fun s : ZMod q ↦
      (slotDensity g (fun j t ↦ slotHit d R K q j ω t) i s-
        (1/(2*periodLength (oddLengths d) : ℝ))^(r-1))^2)) ≤
      packingAV r (periodLength (oddLengths d)) R q := by
  dsimp only
  let L := periodLength (oddLengths d)
  let K := chunkCount (2*R*L) q
  have hL : 0<L := periodLength_pos d i₀
  have hq0 : 0<q := (Fact.out : q.Prime).pos
  have hq : 2*(K*(R*L))<q := by
    have h := (chunkCount_bounds (show 0<2*R*L by positivity) hq0).1
    dsimp [K]
    nlinarith only [h]
  have hK : 0<K := chunkCount_pos (by positivity) hq'
  have h := concrete_slot_variance d R K i₀ hK hq g hg hpair i
  have hcat : (catalogSet d R K q).card≤q := by
    simpa only [ZMod.card] using (Finset.card_le_univ (catalogSet d R K q))
  have hc := catalogSet_card d R K q i₀ hq
  have hs : ((shortResidues q (R*L)).card : ℝ)≤2*(R : ℝ)*L+1 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_assoc] using
      (Nat.cast_le.mpr (shortResidues_card q (R*L)) : ((shortResidues q (R*L)).card : ℝ)≤((2*(R*L)+1 : ℕ) : ℝ))
  have hR2 : ((R-2 : ℕ) : ℝ)=(R : ℝ)-2 := by rw [Nat.cast_sub hR]; norm_num
  have hqpos : (0 : ℝ)<q := by exact_mod_cast hq0
  apply h.trans
  rw [Nat.cast_add,Nat.cast_sub hcat]
  simp only [hc,Nat.cast_mul,Nat.cast_ofNat,hR2]
  change 3*(2*(((r-1 : ℕ) : ℝ)*((q : ℝ)-2*(K : ℝ)*(((R : ℝ)-2)*L))/q+
      2*((r-1 : ℕ) : ℝ)^2*((shortResidues q (R*L)).card : ℝ)/q)+
      ((r-1 : ℕ) : ℝ)^2*((q : ℝ)-2*(K : ℝ)*(((R : ℝ)-2)*L)+2*(((R : ℝ)-2)*L))/q)≤_
  have hshort := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ)≤2*((r-1 : ℕ) : ℝ)^2)) hqpos.le
  dsimp [packingAV]
  change _≤3*(2*(((r-1 : ℕ) : ℝ)*(1-2*((R : ℝ)-2)*L*((K : ℝ)/q))+
      2*((r-1 : ℕ) : ℝ)^2*(2*(R : ℝ)*L+1)*(1/q))+
      ((r-1 : ℕ) : ℝ)^2*(1-2*((R : ℝ)-2)*L*((K : ℝ)/q)+2*((R : ℝ)-2)*L*(1/q)))
  have hqne := hqpos.ne'
  field_simp at hshort ⊢
  nlinarith only [hshort]

lemma concrete_slot_nv {r q R : ℕ} [Fact q.Prime]
    (d : Fin r → ℕ) (i₀ : Fin r) (hR : 1≤R)
    (ω : SlotChoices d (chunkCount (2*R*periodLength (oddLengths d)) q)) :
    ((slotVertices (fun i t ↦ slotHit d R
      (chunkCount (2*R*periodLength (oddLengths d)) q) q i ω t)).card : ℝ)=
      (q : ℝ)*packingNV r (periodLength (oddLengths d)) R q := by
  have hL := periodLength_pos d i₀
  have hq0 := (Fact.out : q.Prime).pos
  have hq : 2*(chunkCount (2*R*periodLength (oddLengths d)) q*
      (R*periodLength (oddLengths d)))<q := by
    have h := (chunkCount_bounds (show 0<2*R*periodLength (oddLengths d) by positivity) hq0).1
    nlinarith only [h]
  rw [concrete_slot_vertices_card d R _ hq]
  simp only [Nat.cast_mul,Nat.cast_sub hR,Nat.cast_one]
  unfold packingNV
  have hqne : (q : ℝ)≠0 := by exact_mod_cast hq0.ne'
  field_simp

end
end AsymptoticallyMinimalLittlewood.Packing

end OAI

end

/-! ## OAI.Analysis.Littlewood.IntervalPacking -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset Nibble Filter Topology
attribute [local instance] Classical.propDecidable

lemma scaled_slot_conditions {q v e p T n b r : ℝ} (hq : 0<q) (hp : 0<p)
    (hv : q^2≤v) (h1 : 1/q≤e*p) (h2 : T/q≤p) (h3 : T/q≤n-b)
    (h4 : b≤e*p/2) (h5 : n≤r) :
    T≤(v/q)*p ∧ T≤q*n-q*b ∧ v/q^2≤e*((v/q)*p) ∧
      (q*n)*(v/q^2)≤(r/p)*((v/q)*p) ∧
      (q*b)*(v/q^2)≤e*((v/q)*p)/2 := by
  let C := v/q^2
  have hC : 1≤C := (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by simpa using hv)
  have hC0 : 0≤C := le_trans zero_le_one hC
  have hD : (v/q)*p=q*p*C := by dsimp [C]; field_simp
  have h1' : 1≤q*(e*p) := by simpa only [mul_comm] using (div_le_iff₀ hq).mp h1
  have h2' : T≤q*p := by simpa only [mul_comm] using (div_le_iff₀ hq).mp h2
  have h3' : T≤q*(n-b) := by simpa only [mul_comm] using (div_le_iff₀ hq).mp h3
  rw [hD]
  refine ⟨h2'.trans ?_,by nlinarith only [h3'],?_,?_,?_⟩
  · nlinarith only [hC,mul_pos hq hp]
  · change C≤e*(q*p*C)
    have h := mul_le_mul_of_nonneg_right h1' hC0
    nlinarith only [h]
  · change (q*n)*C≤(r/p)*(q*p*C)
    rw [show (r/p)*(q*p*C)=q*r*C by field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hq.le) hC0
  · change (q*b)*C≤e*(q*p*C)/2
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hq.le) hC0
    nlinarith only [h]

lemma choose_matching_loss {r L : ℕ} (hr : 0<r) (hL : 0<L) {t : ℝ}
    (ht0 : 0≤t) (ht : t<1/(2*L : ℝ)) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ (r : ℝ)*t<(1-η)*((r : ℝ)/(2*L)) := by
  let η := (1-2*L*t)/2
  have hL' : (0 : ℝ)<2*L := by positivity
  have ht' := (lt_div_iff₀ hL').mp ht
  have hlt : t<(1-η)/(2*L) := by apply (lt_div_iff₀ hL').mpr; dsimp [η]; nlinarith
  have hr' : (0 : ℝ)<r := by exact_mod_cast hr
  refine ⟨η,by dsimp [η]; nlinarith,by dsimp [η]; nlinarith,?_⟩
  calc
    (r : ℝ)*t < r*((1-η)/(2*L)) := mul_lt_mul_of_pos_left hlt hr'
    _ = (1-η)*((r : ℝ)/(2*L)) := by ring

lemma integer_slot_matching {r m : ℕ} (hr : 2≤r)
    (a : Fin r → Fin m → ℤ)
    (ha : ∀ j, (fun k ↦ (a j k : ℚ))≠0)
    (hnp : ∀ j l, j≠l → ∀ c : ℚ,
      (fun k ↦ (a l k : ℚ))≠c • (fun k ↦ (a j k : ℚ)))
    (d : Fin r → ℕ) {t : ℝ} (ht0 : 0<t) (ht : t<1/(2*periodLength (oddLengths d) : ℝ)) :
    ∃ q R K : ℕ, q.Prime ∧ 3≤R ∧ 0<K ∧ 2*(K*(R*periodLength (oddLengths d)))<q ∧
      ∃ ω : SlotChoices d K, ∃ M : Finset (Fin m → ZMod q),
        (∀ y∈M, ∀ i, slotHit d R K q i ω (dotProduct (fun k ↦ (a i k : ZMod q)) y)) ∧
        (∀ y∈M, ∀ z∈M, y≠z → ∀ i,
          dotProduct (fun k ↦ (a i k : ZMod q)) y≠dotProduct (fun k ↦ (a i k : ZMod q)) z) ∧
        t*q<(M.card : ℝ) := by
  classical
  let i₀ : Fin r := ⟨0,by omega⟩
  let i₁ : Fin r := ⟨1,by omega⟩
  have hi : i₀≠i₁ := by intro h; have := congrArg Fin.val h; simp [i₀,i₁] at this
  have hr0 : 0<r := by omega
  let L := periodLength (oddLengths d)
  have hL : 0<L := periodLength_pos d i₀
  let p : ℝ := (1/(2*L : ℝ))^(r-1)
  have hp : 0<p := by dsimp [p]; positivity
  obtain ⟨η,hη,hη₁,hmargin⟩ := choose_matching_loss hr0 hL ht0.le ht
  obtain ⟨e,T,he,hT,hmatch⟩ := random_slot_matching (I := Fin r)
    (by simpa only [Fintype.card_fin] using (show 1≤r by omega)) (K₀ := (r : ℝ)/p) (by positivity) hη hη₁
  obtain ⟨R,hR,hBR,hSR,hNR,hMR⟩ := packing_choose_R hr0 hL he hp hmargin
  have hR0 : 0<R := by omega
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (packing_eventual_parameters hL hR0 he hp hBR hSR hNR hMR (T := T))
  obtain ⟨Q₀,hQ₀⟩ := integer_rows_eventual_pair_rank a ha hnp
  obtain ⟨q,hqq,hprime⟩ := Nat.exists_infinite_primes (max Q (max (Q₀+1) (2*R*L+1)))
  have hq0 : 0<q := hprime.pos
  have : Fact q.Prime := ⟨hprime⟩
  have hqpos : (0 : ℝ)<q := by exact_mod_cast hq0
  have hqq' : 2*R*L<q := by omega
  have hqpar := hQ q (by omega)
  let K := chunkCount (2*R*L) q
  have hK : 0<K := chunkCount_pos (by positivity) hqq'
  have hqslot : 2*(K*(R*L))<q := by
    have h := (chunkCount_bounds (show 0<2*R*L by positivity) hq0).1
    nlinarith only [h]
  let g : Fin r → (Fin m → ZMod q) →ₗ[ZMod q] ZMod q :=
    fun i ↦ dotForm (fun k ↦ (a i k : ZMod q))
  have hpair : ∀ i j, i≠j → Function.Surjective ((g i).prod (g j)) :=
    hQ₀ q inferInstance (by omega)
  have hg (i : Fin r) : Function.Surjective (g i) := by
    have hj : ∃ j : Fin r, i≠j := by
      by_cases h : i=i₀
      · exact ⟨i₁,h ▸ hi⟩
      · exact ⟨i₀,h⟩
    obtain ⟨j,hj⟩ := hj
    intro s
    obtain ⟨y,hy⟩ := hpair i j hj (s,0)
    exact ⟨y,congrArg Prod.fst hy⟩
  have hV : (q : ℝ)^2≤Fintype.card (Fin m → ZMod q) := by
    have h := Fintype.card_le_of_surjective _ (hpair i₀ i₁ hi)
    have h' : q*q≤Fintype.card (Fin m → ZMod q) := by
      simpa only [Fintype.card_prod,ZMod.card] using h
    rw [pow_two]
    exact_mod_cast h'
  have hc := scaled_slot_conditions hqpos hp hV hqpar.1 hqpar.2.1 hqpar.2.2.1
    hqpar.2.2.2.1 hqpar.2.2.2.2.1
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨ω,M,hM,hdis,hsize⟩ := hmatch g (fun i s ω ↦ slotHit d R K q i ω s)
    p (max (packingAV r L R q) 0) ((q : ℝ)*packingBV r L R e p q) ((q : ℝ)*packingNV r L R q)
    hg hpair hp (mul_nonneg hqpos.le (packingBV_nonneg r L R q e p))
    (fun i ↦ (concrete_slot_variance_le_av d R i₀ (by omega) hqq' g hg hpair i).trans (le_max_left _ _))
    (by simp only [Fintype.card_fin,ZMod.card,packingBV]; ring_nf; exact le_rfl)
    (fun ω ↦ concrete_slot_nv d i₀ (by omega) ω)
    (by simpa only [ZMod.card] using hc.1)
    hc.2.1
    (by simpa only [ZMod.card] using hc.2.2.1)
    (by simpa only [ZMod.card] using hc.2.2.2.1)
    (by simpa only [ZMod.card] using hc.2.2.2.2)
  refine ⟨q,R,K,hprime,hR,hK,hqslot,ω,M,?_,?_,?_⟩
  · intro y hy i
    have hm := hM hy
    simp only [slotEdges,Finset.mem_filter,Finset.mem_univ,true_and] at hm
    exact hm i
  · intro y hy z hz hyz i hEq
    have hd := hdis hy hz hyz
    have hyv : (i,g i y)∈slotSupport g y := by simp [slotSupport]
    change g i y=g i z at hEq
    have hzv : (i,g i y)∈slotSupport g z := by rw [hEq]; simp [slotSupport]
    exact Finset.disjoint_left.mp hd hyv hzv
  · have hstrict := mul_lt_mul_of_pos_right hqpar.2.2.2.2.2 hqpos
    simp only [Fintype.card_fin] at hsize
    have hrpos : (0 : ℝ)<r := by exact_mod_cast hr0
    nlinarith only [hstrict,hsize,hrpos]

end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

def circleInterval (c : UnitAddCircle) (ℓ : ℝ) : Set UnitAddCircle :=
  {z | ∃ t : ℝ, |t|≤ℓ/2 ∧ z=c+(t : UnitAddCircle)}

lemma circleInterval_disjoint_of_lifts {a b u v : ℝ}
    (ha : |a|+u/2<1/2) (hb : |b|+v/2<1/2) (hsep : (u+v)/2< |a-b|) :
    Disjoint (circleInterval (a : UnitAddCircle) u) (circleInterval (b : UnitAddCircle) v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t,ht,hz⟩ ⟨s,hs,hz'⟩
  have he : ((a+t : ℝ) : UnitAddCircle)=((b+s : ℝ) : UnitAddCircle) := by
    simpa only [AddCircle.coe_add] using hz.symm.trans hz'
  have ht' : |a+t|<1/2 := by linarith [abs_add_le a t]
  have hs' : |b+s|<1/2 := by linarith [abs_add_le b s]
  have he' : a+t=b+s := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := (-1/2 : ℝ)) (p := (1 : ℝ))
    (show a+t∈Set.Ico (-1/2 : ℝ) (-1/2+1) from ⟨by linarith [(abs_lt.mp ht').1],by linarith [(abs_lt.mp ht').2]⟩)
    (show b+s∈Set.Ico (-1/2 : ℝ) (-1/2+1) from ⟨by linarith [(abs_lt.mp hs').1],by linarith [(abs_lt.mp hs').2]⟩)).mp he
  have h : |a-b|≤(u+v)/2 := by
    rw [show a-b=s-t by linarith]
    have hst := abs_sub s t
    linarith
  exact (not_lt_of_ge h) hsep

lemma slots_separated {r K R : ℕ} (d : Fin r → ℕ) (ω : SlotChoices d K)
    (k l : Fin K) (p t : Fin (R-1)) (i j : Fin r)
    (hne : (k,p,i)≠(l,t,j)) :
    slotLeft (oddLengths d) R (ω k).1 k p i+oddLengths d i≤
      slotLeft (oddLengths d) R (ω l).1 l t j ∨
    slotLeft (oddLengths d) R (ω l).1 l t j+oddLengths d j≤
      slotLeft (oddLengths d) R (ω k).1 k p i := by
  have hp : (p : ℕ)+1<R := by omega
  have ht : (t : ℕ)+1<R := by omega
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · exact Or.inl (slots_separated_chunks _ R (ω k).1.isLt hp hkl i j).le
  · rcases lt_trichotomy p t with hpt | rfl | htp
    · exact Or.inl (slots_separated_same_chunk _ R (ω k).1 k (i := i) (j := j) (Or.inl hpt))
    · have hij : i≠j := fun h ↦ hne (by rw [h])
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact Or.inl (slots_separated_same_chunk _ R (ω k).1 k (i := i) (j := j) (Or.inr ⟨rfl,hij⟩))
      · exact Or.inr (slots_separated_same_chunk _ R (ω k).1 k (i := j) (j := i) (Or.inr ⟨rfl,hji⟩))
    · exact Or.inr (slots_separated_same_chunk _ R (ω k).1 k (i := j) (j := i) (Or.inl htp))
  · exact Or.inr (slots_separated_chunks _ R (ω l).1.isLt ht hlk j i).le

lemma actual_centers_separated {r K R : ℕ} (d : Fin r → ℕ) (ω : SlotChoices d K)
    (k l : Fin K) (p t : Fin (R-1)) (i j : Fin r)
    (hne : (k,p,i)≠(l,t,j)) :
    ((oddLengths d i : ℝ)+oddLengths d j)/2 ≤
      |(siteCenter d R (ω k).1 k p i : ℝ)-siteCenter d R (ω l).1 l t j| := by
  obtain h | h := slots_separated d ω k l p t i j hne
  · have h' : ((slotLeft (oddLengths d) R (ω k).1 k p i : ℕ) : ℝ)+oddLengths d i≤
        slotLeft (oddLengths d) R (ω l).1 l t j := by exact_mod_cast h
    apply le_trans _ (neg_le_abs _)
    dsimp [siteCenter,oddLengths] at *
    push_cast at *
    linarith
  · have h' : ((slotLeft (oddLengths d) R (ω l).1 l t j : ℕ) : ℝ)+oddLengths d j≤
        slotLeft (oddLengths d) R (ω k).1 k p i := by exact_mod_cast h
    apply le_trans _ (le_abs_self _)
    dsimp [siteCenter,oddLengths] at *
    push_cast at *
    linarith

lemma siteCenter_margin {r K R : ℕ} (d : Fin r → ℕ) (ω : SlotChoices d K)
    (k : Fin K) (p : Fin (R-1)) (i : Fin r) :
    (oddLengths d i : ℝ)/2 < siteCenter d R (ω k).1 k p i ∧
    (siteCenter d R (ω k).1 k p i : ℝ)+(oddLengths d i : ℝ)/2 <
      K*(R*periodLength (oddLengths d)) := by
  have h := (slotLeft_bounds (oddLengths d) R (chunk := (k : ℕ)) (ω k).1.isLt
    (show (p : ℕ)+1<R by omega) i).2
  have hk : ((k : ℕ)+1)*(R*periodLength (oddLengths d))≤K*(R*periodLength (oddLengths d)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hb : (slotLeft (oddLengths d) R (ω k).1 k p i : ℝ)+oddLengths d i+1≤
      K*(R*periodLength (oddLengths d)) := by
    have hh : slotLeft (oddLengths d) R (ω k).1 k p i+oddLengths d i+1≤K*(R*periodLength (oddLengths d)) := by omega
    exact_mod_cast hh
  have hz : (0 : ℝ) ≤ slotLeft (oddLengths d) R (ω k).1 k p i := Nat.cast_nonneg _
  dsimp [siteCenter,oddLengths] at *
  push_cast at *
  constructor <;> linarith

def signedLift (e : Bool) (x : ℝ) : ℝ := if e then x else -x

lemma signedLift_abs (e : Bool) (x : ℝ) : |signedLift e x|=|x| := by cases e <;> simp [signedLift]

lemma signedLift_separation {x y u v : ℝ} (hx : u/2<x) (hy : v/2<y)
    (e f : Bool) (h : e=f → (u+v)/2≤|x-y|) :
    (u+v)/2≤|signedLift e x-signedLift f y| := by
  cases e <;> cases f <;> simp only [signedLift,Bool.false_eq_true,↓reduceIte] at *
  · simpa only [neg_sub_neg,abs_sub_comm] using h trivial
  · have hh : (u+v)/2<x+y := by linarith
    have hl := le_abs_self (x+y)
    rw [show -x-y=-(x+y) by ring,abs_neg]
    exact hh.le.trans hl
  · have hh : (u+v)/2<x+y := by linarith
    rw [sub_neg_eq_add]
    exact hh.le.trans (le_abs_self _)
  · exact h trivial

lemma circle_slots_disjoint {r K R q : ℕ} (d : Fin r → ℕ) (ω : SlotChoices d K)
    (hq : 2*(K*(R*periodLength (oddLengths d)))<q)
    (k l : Fin K) (p t : Fin (R-1)) (i j : Fin r) (e f : Bool)
    (hne : (e,k,p,i)≠(f,l,t,j)) {u v : ℝ}
    (hu : u<(oddLengths d i : ℝ)/q) (hv : v<(oddLengths d j : ℝ)/q) :
    Disjoint (circleInterval ((signedLift e (siteCenter d R (ω k).1 k p i)/q : ℝ) : UnitAddCircle) u)
      (circleInterval ((signedLift f (siteCenter d R (ω l).1 l t j)/q : ℝ) : UnitAddCircle) v) := by
  have hq0 : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq' : (2 : ℝ)*(K*(R*periodLength (oddLengths d)))<q := by exact_mod_cast hq
  have ⟨hxi,hx⟩ := siteCenter_margin d ω k p i
  have ⟨hyj,hy⟩ := siteCenter_margin d ω l t j
  have hxi0 : (0 : ℝ)<siteCenter d R (ω k).1 k p i := lt_trans (by dsimp [oddLengths]; positivity) hxi
  have hyj0 : (0 : ℝ)<siteCenter d R (ω l).1 l t j := lt_trans (by dsimp [oddLengths]; positivity) hyj
  apply circleInterval_disjoint_of_lifts
  · rw [abs_div,signedLift_abs,abs_of_pos hq0,abs_of_pos hxi0]
    have hu' := (lt_div_iff₀ hq0).mp hu
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
    have hxx : 2*(siteCenter d R (ω k).1 k p i : ℝ)+u*q<q := by linarith
    have hd : (2*(siteCenter d R (ω k).1 k p i : ℝ)+u*q)/q<1 := (div_lt_iff₀ hq0).mpr (by simpa using hxx)
    have he : (siteCenter d R (ω k).1 k p i / (q : ℝ)+u/2)*2 = (2*(siteCenter d R (ω k).1 k p i : ℝ)+u*q)/q := by field_simp
    rw [he]
    exact hd
  · rw [abs_div,signedLift_abs,abs_of_pos hq0,abs_of_pos hyj0]
    have hv' := (lt_div_iff₀ hq0).mp hv
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
    have hyy : 2*(siteCenter d R (ω l).1 l t j : ℝ)+v*q<q := by linarith
    have hd : (2*(siteCenter d R (ω l).1 l t j : ℝ)+v*q)/q<1 := (div_lt_iff₀ hq0).mpr (by simpa using hyy)
    have he : (siteCenter d R (ω l).1 l t j / (q : ℝ)+v/2)*2 = (2*(siteCenter d R (ω l).1 l t j : ℝ)+v*q)/q := by field_simp
    rw [he]
    exact hd
  · rw [← sub_div,abs_div,abs_of_pos hq0]
    apply (lt_div_iff₀ hq0).mpr
    have hu' := (lt_div_iff₀ hq0).mp hu
    have hv' := (lt_div_iff₀ hq0).mp hv
    have hsep := signedLift_separation hxi hyj e f (by
      intro hef
      apply actual_centers_separated d ω k l p t i j
      intro heq
      apply hne
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj heq |>.imp_left id
      exact hef ▸ rfl)
    nlinarith only [hu',hv',hsep]

end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

def signedCircle (e : Bool) (z : UnitAddCircle) : UnitAddCircle := if e then z else -z

lemma zmod_dot_circle {q m : ℕ} [NeZero q] (a : Fin m → ℤ) (y : Fin m → ZMod q) :
    ZMod.toAddCircle (dotProduct (fun k ↦ (a k : ZMod q)) y)=
      ∑ k, (a k) • ZMod.toAddCircle (y k) := by
  simp only [dotProduct,← zsmul_eq_mul,map_sum,map_zsmul]

lemma signedSite_circle {q : ℕ} [NeZero q] (e f : Bool) (c : ℕ) :
    signedCircle e (ZMod.toAddCircle (signedSite q f c))=
      ((signedLift (e==f) c/(q : ℝ) : ℝ) : UnitAddCircle) := by
  cases e <;> cases f <;>
    simp [signedCircle,signedSite,signedLift,ZMod.toAddCircle_natCast,neg_div]

theorem signed_interval_packing {r m : ℕ} (hr : 2≤r)
    (a : Fin r → Fin m → ℤ)
    (ha : ∀ j, (fun k ↦ (a j k : ℚ))≠0)
    (hnp : ∀ j l, j≠l → ∀ c : ℚ,
      (fun k ↦ (a l k : ℚ))≠c • (fun k ↦ (a j k : ℚ)))
    (w : Fin r → ℝ) (hw : ∀ i, 0<w i) (hs : 2*∑ i, w i<1) :
    ∃ H : ℕ, 1≤H ∧ ∃ θ : Fin H → Fin m → UnitAddCircle,
      ∀ e f : Bool, ∀ i j : Fin r, ∀ h v : Fin H, (e,i,h)≠(f,j,v) →
        Disjoint (circleInterval (signedCircle e (∑ k, a i k • θ h k)) (w i/H))
          (circleInterval (signedCircle f (∑ k, a j k • θ v k)) (w j/H)) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨d,hd⟩ := choose_odd_lengths w hw hs
  let L := periodLength (oddLengths d)
  have hLi (i : Fin r) : (0 : ℝ)<oddLengths d i := by dsimp [oddLengths]; positivity
  have hL : (0 : ℝ)<L := by exact_mod_cast periodLength_pos d (Classical.arbitrary (Fin r))
  have hdr (i : Fin r) : w i/(oddLengths d i : ℝ)<1/(2*L) := by
    have hdi : w i<(oddLengths d i : ℝ)/(2*L) := by
      simpa only [L,periodLength,oddLengths,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hd i
    rw [div_lt_div_iff₀ (hLi i) (by positivity)]
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ)<2*L)).mp hdi
    simpa only [one_mul] using hh
  obtain ⟨i₀,_,himax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ w i/(oddLengths d i : ℝ)) Finset.univ_nonempty
  obtain ⟨t,htlow,hthi⟩ := exists_between (hdr i₀)
  have ht0 : 0<t := (div_pos (hw i₀) (hLi i₀)).trans htlow
  have hti (i : Fin r) : w i/(oddLengths d i : ℝ)<t := (himax i (Finset.mem_univ i)).trans_lt htlow
  obtain ⟨q,R,K,hq,hR,hK,hqslot,ω,M,hhit,hdis,hsize⟩ := integer_slot_matching hr a ha hnp d ht0 hthi
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq0 : (0 : ℝ)<q := by exact_mod_cast hq.pos
  have hM0 : 0<M.card := by have hh := (mul_pos ht0 hq0).trans hsize; exact_mod_cast hh
  have hMpos : (0 : ℝ)<M.card := by exact_mod_cast hM0
  let y : Fin M.card → M := M.equivFin.symm
  have hyinj : Function.Injective y := M.equivFin.symm.injective
  have hyhit (i : Fin r) (h : Fin M.card) : ∃ k : Fin K, ∃ p : Fin (R-1),
      dotProduct (fun k ↦ (a i k : ZMod q)) (y h).val=
        signedSite q (ω k).2 (siteCenter d R (ω k).1 k p i) := hhit (y h) (y h).property i
  choose k p hcenter using hyhit
  let θ : Fin M.card → Fin m → UnitAddCircle := fun h l ↦ ZMod.toAddCircle ((y h).val l)
  have hwidth (i : Fin r) : w i/(M.card : ℝ)<(oddLengths d i : ℝ)/q := by
    have hh := (div_lt_iff₀ (hLi i)).mp (hti i)
    have hhmul := mul_lt_mul_of_pos_right hh hq0
    have hsmul := mul_lt_mul_of_pos_left hsize (hLi i)
    rw [div_lt_div_iff₀ hMpos hq0]
    nlinarith only [hhmul,hsmul]
  have hcircle (e : Bool) (i : Fin r) (h : Fin M.card) :
      signedCircle e (∑ l, a i l • θ h l)=
        ((signedLift (e==(ω (k i h)).2) (siteCenter d R (ω (k i h)).1 (k i h) (p i h) i)/q : ℝ) : UnitAddCircle) := by
    change signedCircle e (∑ l, a i l • ZMod.toAddCircle ((y h).val l))=_
    rw [← zmod_dot_circle,hcenter i h]
    exact signedSite_circle e (ω (k i h)).2 _
  refine ⟨M.card,by omega,θ,?_⟩
  intro e f i j h v hne
  rw [hcircle,hcircle]
  apply circle_slots_disjoint d ω hqslot (k i h) (k j v) (p i h) (p j v) i j
    (e==(ω (k i h)).2) (f==(ω (k j v)).2) ?_ (hwidth i) (hwidth j)
  intro heq
  obtain ⟨hef,hpair⟩ := Prod.mk.inj heq
  obtain ⟨hk,hpair⟩ := Prod.mk.inj hpair
  obtain ⟨hp,hij⟩ := Prod.mk.inj hpair
  subst j
  have hdot : dotProduct (fun l ↦ (a i l : ZMod q)) (y h).val=
      dotProduct (fun l ↦ (a i l : ZMod q)) (y v).val := by
    rw [hcenter,hcenter,hk,hp]
  have hy : (y h).val=(y v).val := by
    by_contra hy
    exact hdis (y h) (y h).property (y v) (y v).property hy i hdot
  have hv : h=v := hyinj (Subtype.ext hy)
  subst v
  have hef' : e=f := by cases e <;> cases f <;> cases (ω (k i h)).2 <;> simp_all
  exact hne (by rw [hef'])

end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators
open Finset

lemma signed_interval_packing_fintype {I J : Type} [Fintype I] [Fintype J]
    (hr : 2≤Fintype.card I) (a : I → J → ℤ)
    (ha : ∀ i, a i≠0)
    (hnp : ∀ i j, i≠j → ∀ c : ℝ, ¬∀ k, (a j k : ℝ)=c*(a i k : ℝ))
    (w : I → ℝ) (hw : ∀ i, 0<w i) (hs : 2*∑ i, w i<1) :
    ∃ H : ℕ, 1≤H ∧ ∃ θ : Fin H → J → UnitAddCircle,
      ∀ e f : Bool, ∀ i j : I, ∀ h v : Fin H, (e,i,h)≠(f,j,v) →
        Disjoint (circleInterval (signedCircle e (∑ k, a i k • θ h k)) (w i/H))
          (circleInterval (signedCircle f (∑ k, a j k • θ v k)) (w j/H)) := by
  classical
  let E := Fintype.equivFin I
  let F := Fintype.equivFin J
  let A (i : Fin (Fintype.card I)) (k : Fin (Fintype.card J)) := a (E.symm i) (F.symm k)
  have hA (i) : (fun k ↦ (A i k : ℚ))≠0 := by
    intro hz
    apply ha (E.symm i)
    funext k
    have hh := congrFun hz (F k)
    simpa only [A,Equiv.symm_apply_apply,Pi.zero_apply,Int.cast_eq_zero] using hh
  have hNP (i j) (hij : i≠j) (c : ℚ) :
      (fun k ↦ (A j k : ℚ))≠c • (fun k ↦ (A i k : ℚ)) := by
    intro he
    apply hnp (E.symm i) (E.symm j) (fun h ↦ hij (E.symm.injective h)) (c : ℝ)
    intro k
    have hh := congrFun he (F k)
    simp only [A,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul] at hh
    exact_mod_cast hh
  obtain ⟨H,hH,θ,hθ⟩ := signed_interval_packing hr A hA hNP (w ∘ E.symm)
    (fun i ↦ hw _) (by simpa only [Function.comp_apply,Equiv.sum_comp] using hs)
  refine ⟨H,hH,(fun h k ↦ θ h (F k)),?_⟩
  intro e f i j h v hne
  have hh := hθ e f (E i) (E j) h v (by
    intro he
    apply hne
    obtain ⟨hef,hij,hv⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    exact Prod.ext hef (Prod.ext (E.injective hij) hv))
  simpa only [A,Function.comp_apply,Equiv.symm_apply_apply,← Equiv.sum_comp F] using hh

/-- The minor degenerate-cardinality case is absorbed by a zero-coefficient
fresh frequency. Only geometry is padded; the auxiliary polynomial is unchanged. -/
theorem signed_interval_packing_general {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] (a : I → J → ℤ) (ha : ∀ i, a i≠0)
    (hnp : ∀ i j, i≠j → ∀ c : ℝ, ¬∀ k, (a j k : ℝ)=c*(a i k : ℝ))
    (w : I → ℝ) (hw : ∀ i, 0<w i) (hs : 2*∑ i, w i<1) :
    ∃ H : ℕ, 1≤H ∧ ∃ θ : Fin H → J → UnitAddCircle,
      ∀ e f : Bool, ∀ i j : I, ∀ h v : Fin H, (e,i,h)≠(f,j,v) →
        Disjoint (circleInterval (signedCircle e (∑ k, a i k • θ h k)) (w i/H))
          (circleInterval (signedCircle f (∑ k, a j k • θ v k)) (w j/H)) := by
  classical
  let A : Option I → Option J → ℤ := fun i k ↦ match i,k with
    | none,none => 1 | some i,some k => a i k | _,_ => 0
  let W : Option I → ℝ := fun i ↦ match i with
    | none => (1-2*∑ i, w i)/4 | some i => w i
  have hcard : 2≤Fintype.card (Option I) := by
    rw [Fintype.card_option]
    have := Fintype.card_pos_iff.mpr (inferInstance : Nonempty I)
    omega
  have hA (i : Option I) : A i≠0 := by
    cases i with
    | none => intro h; have := congrFun h none; simp [A] at this
    | some i =>
      intro h
      apply ha i
      funext k
      have := congrFun h (some k)
      simpa [A] using this
  have hNP (i j : Option I) (hij : i≠j) (c : ℝ) :
      ¬∀ k, (A j k : ℝ)=c*(A i k : ℝ) := by
    intro he
    cases i with
    | none =>
      cases j with
      | none => exact hij rfl
      | some j =>
        apply ha j
        funext k
        have hh := he (some k)
        simpa [A] using hh
    | some i =>
      cases j with
      | none => have hh := he none; norm_num [A] at hh
      | some j =>
        exact hnp i j (fun h ↦ hij (congrArg some h)) c (fun k ↦ by simpa [A] using he (some k))
  have hW (i : Option I) : 0<W i := by
    cases i with
    | none => dsimp [W]; linarith
    | some i => exact hw i
  have hsum : 2*∑ i, W i<1 := by
    rw [Fintype.sum_option]
    change 2*((1-2*∑ i, w i)/4+∑ i, w i)<1
    linarith
  obtain ⟨H,hH,θ,hθ⟩ := signed_interval_packing_fintype hcard A hA hNP W hW hsum
  refine ⟨H,hH,(fun h k ↦ θ h (some k)),?_⟩
  intro e f i j h v hne
  have hh := hθ e f (some i) (some j) h v (by
    intro he
    apply hne
    obtain ⟨hef,hij,hv⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    exact Prod.ext hef (Prod.ext (Option.some.inj hij) hv))
  simpa only [Fintype.sum_option,A,zero_smul,zero_add,W] using hh

end
end AsymptoticallyMinimalLittlewood.Packing

end OAI

end

/-! ## OAI.Analysis.Littlewood.BinaryPacket -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uE uX

namespace AsymptoticallyMinimalLittlewood
namespace Auxiliary
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped BigOperators ComplexConjugate ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma integral_circle_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x) = if n=0 then 1 else 0 := by
  have hh := congrFun (fourierCoeff_fourier (T := (1:ℝ)) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using! hh

def cosine (x : UnitAddCircle) : ℝ := (fourier 1 x).re

@[fun_prop] lemma cosine_continuous : Continuous cosine := Complex.continuous_re.comp (fourier 1).continuous

lemma cosine_abs_le (x : UnitAddCircle) : |cosine x| ≤ 1 := by
  simpa only [cosine, fourier_apply, Circle.norm_coe] using Complex.abs_re_le_norm (fourier 1 x)

lemma cosine_cast (x : UnitAddCircle) :
    (cosine x : ℂ) = (fourier 1 x + fourier (-1) x)/2 := by
  rw [fourier_neg]
  apply Complex.ext <;> simp [cosine]

lemma integral_cosine : (∫ x : UnitAddCircle, cosine x) = 0 := by
  have hi : Integrable (fun x : UnitAddCircle ↦ fourier 1 x) := (fourier 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : UnitAddCircle, (fourier 1 x).re) = 0
  have hr : (∫ x : UnitAddCircle, (fourier 1 x).re) = (∫ x : UnitAddCircle, fourier 1 x).re := by
    simpa using! integral_re hi
  rw [hr, integral_circle_fourier]
  norm_num

lemma integral_cosine_sq : (∫ x : UnitAddCircle, cosine x ^ 2) = 1/2 := by
  have hp (x : UnitAddCircle) : ((cosine x ^ 2 : ℝ) : ℂ) =
      (fourier 2 x + 2 + fourier (-2) x)/4 := by
    rw [Complex.ofReal_pow, cosine_cast, div_pow, add_sq]
    have h1 : fourier (1:ℤ) x * fourier 1 x = fourier 2 x := by
      rw [← fourier_add]; norm_num
    have h2 : fourier (-1:ℤ) x * fourier (-1) x = fourier (-2) x := by
      rw [← fourier_add]; norm_num
    have h3 : fourier (1:ℤ) x * fourier (-1) x = 1 := by rw [← fourier_add]; norm_num
    rw [pow_two, pow_two, h1, h2]
    calc
      _ = (fourier 2 x + 2*(fourier 1 x*fourier (-1) x) + fourier (-2) x)/4 := by ring
      _ = _ := by rw [h3]; ring
  have hh : ((∫ x : UnitAddCircle, cosine x ^ 2 : ℝ) : ℂ) = (1/2:ℂ) := by
    have hr : (∫ x : UnitAddCircle, ((cosine x ^ 2 : ℝ) : ℂ)) =
        ((∫ x : UnitAddCircle, cosine x^2 : ℝ) : ℂ) := by
      simpa using! (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure UnitAddCircle)) (f := fun x : UnitAddCircle ↦ cosine x^(2:ℕ)))
    rw [← hr]
    simp_rw [hp]
    rw [integral_div, integral_add, integral_add, integral_circle_fourier,
      integral_circle_fourier, integral_const]
    · norm_num
    all_goals apply Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hr := congrArg Complex.re hh
  simpa using hr

lemma integral_pi_cons {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (n+1) → UnitAddCircle) → E) (hf : Integrable f) :
    (∫ x, f x) = ∫ u : UnitAddCircle, ∫ y : Fin n → UnitAddCircle, f (Fin.cons u y) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ UnitAddCircle) 0).symm
  have hi := he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hf
  rw [← he.integral_comp' f]
  change (∫ z, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ UnitAddCircle) 0).symm z) ∂(volume.prod volume)) = _
  have hp := integral_prod _ hi
  dsimp only [Function.comp_def] at hp
  rw [hp]
  congr 1
  ext u
  congr 1
  ext y
  congr 1
  ext i
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    ]

lemma integrable_cont {X : Type uX} {E : Type uE} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → E} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integral_pi_cons_rev {n : ℕ} {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin (n+1) → UnitAddCircle) → E) (hf : Continuous f) :
    (∫ x, f x) = ∫ y : Fin n → UnitAddCircle, ∫ u : UnitAddCircle, f (Fin.cons u y) := by
  rw [integral_pi_cons f (integrable_cont hf)]
  apply integral_integral_swap
  apply integrable_cont
  exact hf.comp (by fun_prop)

lemma integral_cosine_linear (a b : ℝ) :
    (∫ u : UnitAddCircle, a+b*cosine u) = a := by
  rw [integral_add (integrable_const _) ((integrable_cont cosine_continuous).const_mul _),
    integral_const_mul, integral_cosine]
  simp

lemma integral_cosine_square (a b : ℝ) :
    (∫ u : UnitAddCircle, (a+b*cosine u)^2) = a^2+b^2/2 := by
  have h (u : UnitAddCircle) : (a+b*cosine u)^2 = a^2+2*a*b*cosine u+b^2*cosine u^2 := by ring
  simp_rw [h]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_cosine, integral_cosine_sq]
  · simp; ring
  all_goals apply integrable_cont; fun_prop

open UnitAddTorus

def primitive : (n : ℕ) → (Fin n → ℤ) → Prop
  | 0, _ => False
  | n+1, s => s 0 = 1 ∨ s 0 = -1 ∨ (s 0 = 0 ∧ primitive n (Fin.tail s))

def spectrumSpan {n : ℕ} (P : (Fin n → ℤ) → Prop) :
    Submodule ℂ ((Fin n → UnitAddCircle) → ℂ) :=
  Submodule.span ℂ ((fun s ↦ (mFourier s : (Fin n → UnitAddCircle) → ℂ)) '' {s | P s})

lemma spectrumSpan_mono {n : ℕ} {P Q : (Fin n → ℤ) → Prop} (h : ∀ s, P s → Q s) :
    spectrumSpan P ≤ spectrumSpan Q := by
  apply Submodule.span_mono
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,h s hs,rfl⟩

lemma character_mem {n : ℕ} {P : (Fin n → ℤ) → Prop} {s : Fin n → ℤ} (h : P s) :
    (mFourier s : (Fin n → UnitAddCircle) → ℂ) ∈ spectrumSpan P :=
  Submodule.subset_span ⟨s,h,rfl⟩

lemma character_cons {n : ℕ} (k : ℤ) (s : Fin n → ℤ) (x : Fin (n+1) → UnitAddCircle) :
    mFourier (Fin.cons k s) x = fourier k (x 0)*mFourier s (Fin.tail x) := by
  simp [mFourier, Fin.prod_univ_succ, Fin.tail]

lemma spectrumSpan_lift {n : ℕ} {P : (Fin n → ℤ) → Prop}
    {Q : (Fin (n+1) → ℤ) → Prop} (k : ℤ)
    (h : ∀ s, P s → Q (Fin.cons k s)) {f : (Fin n → UnitAddCircle) → ℂ}
    (hf : f ∈ spectrumSpan P) :
    (fun x : Fin (n+1) → UnitAddCircle ↦ fourier k (x 0)*f (Fin.tail x)) ∈ spectrumSpan Q := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    simpa only [← character_cons] using character_mem (h s hs)
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact (spectrumSpan Q).zero_mem
  | add f g hf hg ihf ihg =>
    convert (spectrumSpan Q).add_mem ihf ihg using 1
    ext x
    simp [mul_add]
  | smul a f hf ih =>
    convert (spectrumSpan Q).smul_mem a ih using 1
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma allSpectrum_mul {n : ℕ} {f g : (Fin n → UnitAddCircle) → ℂ}
    (hf : f ∈ spectrumSpan (fun _ ↦ True)) (hg : g ∈ spectrumSpan (fun _ ↦ True)) :
    f*g ∈ spectrumSpan (fun _ ↦ True) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,_,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t,_,rfl⟩ := hg
      convert character_mem (P := fun _ ↦ True) (s := s+t) trivial using 1
      ext x
      exact (mFourier_add).symm
    | zero => simp
    | add g h hg hh ihg ihh => simpa [mul_add] using (spectrumSpan (n := n) (fun _ ↦ True)).add_mem ihg ihh
    | smul a g hg ih => simpa [mul_smul_comm] using (spectrumSpan (n := n) (fun _ ↦ True)).smul_mem a ih
  | zero => simp
  | add f h hf hh ihf ihh => simpa [add_mul] using (spectrumSpan (n := n) (fun _ ↦ True)).add_mem ihf ihh
  | smul a f hf ih => simpa [smul_mul_assoc] using (spectrumSpan (n := n) (fun _ ↦ True)).smul_mem a ih

lemma allSpectrum_one (n : ℕ) : (1 : (Fin n → UnitAddCircle) → ℂ) ∈ spectrumSpan (fun _ ↦ True) := by
  simpa only [mFourier_zero, ContinuousMap.coe_one] using
    character_mem (P := fun _ ↦ True) (s := (0 : Fin n → ℤ)) trivial

lemma primitive_ne_zero {n : ℕ} {s : Fin n → ℤ} (h : primitive n s) : s ≠ 0 := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    intro hs
    subst hs
    simp only [primitive, Pi.zero_apply, zero_ne_one, false_or] at h
    rcases h with h | ⟨_,h⟩
    · norm_num at h
    · exact ih h rfl

lemma primitive_parallel_scalar {n : ℕ} {s t : Fin n → ℤ}
    (hs : primitive n s) (ht : primitive n t) {c : ℝ}
    (he : ∀ i, (s i : ℝ) = c*(t i : ℝ)) : c=1 ∨ c = -1 := by
  have hc : c ≠ 0 := by
    intro hc
    apply primitive_ne_zero hs
    ext i
    exact_mod_cast (by simpa [hc] using he i : (s i : ℝ) = 0)
  induction n with
  | zero => exact hs.elim
  | succ n ih =>
    by_cases ht0 : t 0 = 0
    · have hs0 : s 0 = 0 := by exact_mod_cast (by simpa [ht0] using he 0 : (s 0 : ℝ) = 0)
      have hs' : primitive n (Fin.tail s) := by simpa [primitive, hs0] using hs
      have ht' : primitive n (Fin.tail t) := by simpa [primitive, ht0] using ht
      exact ih hs' ht' (fun i ↦ he i.succ)
    · have hs0 : s 0 ≠ 0 := by
        intro hs0
        have hz := he 0
        rw [hs0, Int.cast_zero] at hz
        have htR : (t 0 : ℝ) ≠ 0 := by exact_mod_cast ht0
        exact (mul_ne_zero hc htR) hz.symm
      have htsign : t 0 = 1 ∨ t 0 = -1 := by
        rcases ht with h | h | ⟨h,_⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (ht0 h).elim
      have hssign : s 0 = 1 ∨ s 0 = -1 := by
        rcases hs with h | h | ⟨h,_⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (hs0 h).elim
      rcases htsign with h | h <;> rcases hssign with h' | h'
      all_goals have hz := he 0; norm_num [h,h'] at hz; first | left; linarith | right; linarith

lemma integral_character {n : ℕ} (s : Fin n → ℤ) :
    (∫ x : Fin n → UnitAddCircle, mFourier s x) = if s=0 then 1 else 0 := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_circle_fourier]
  by_cases hs : s=0
  · simp [hs]
  · rw [ite_eq_right hs]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa using hi

lemma coeff_finite_sum {n : ℕ} (c : (Fin n → ℤ) →₀ ℂ) (s : Fin n → ℤ) :
    mFourierCoeff (fun x ↦ ∑ t ∈ c.support, c t*mFourier t x) s = c s := by
  classical
  unfold mFourierCoeff
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · have he (t : Fin n → ℤ) :
        (fun x : Fin n → UnitAddCircle ↦ mFourier (-s) x*(c t*mFourier t x)) =
        (fun x ↦ c t*mFourier (t-s) x) := by
      ext x
      rw [sub_eq_add_neg, mFourier_add]
      ring
    simp_rw [he, integral_const_mul, integral_character]
    have hz (t : Fin n → ℤ) : t-s=0 ↔ t=s := sub_eq_zero
    simp_rw [hz, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq' _ _ _ |>.trans (by split_ifs with h <;> simp_all)
  · intro t ht
    apply integrable_cont
    fun_prop

lemma coeff_real_neg {n : ℕ} (f : (Fin n → UnitAddCircle) → ℝ) (s : Fin n → ℤ) :
    mFourierCoeff (fun x ↦ (f x : ℂ)) (-s) = conj (mFourierCoeff (fun x ↦ (f x : ℂ)) s) := by
  unfold mFourierCoeff
  trans ∫ x : Fin n → UnitAddCircle, conj (mFourier (-s) x*(f x : ℂ))
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [mFourier_neg]
  · simpa only [smul_eq_mul] using! integral_conj

lemma parseval_continuous {n : ℕ} (f : C((Fin n → UnitAddCircle), ℂ)) :
    HasSum (fun s ↦ ‖mFourierCoeff f s‖^2) (∫ x, ‖f x‖^2) := by
  have hh := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with x hx
  rw [hx]

def positive : (n : ℕ) → (Fin n → ℤ) → Prop
  | 0, _ => False
  | n+1, s => s 0=1 ∨ (s 0=0 ∧ positive n (Fin.tail s))

lemma positive_primitive {n : ℕ} {s : Fin n → ℤ} (h : positive n s) :
    primitive n s := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with h | ⟨h,ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h,ih ht⟩)

lemma positive_not_neg {n : ℕ} {s : Fin n → ℤ} (h : positive n s) :
    ¬ positive n (-s) := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    intro hn
    rcases h with h | ⟨h,ht⟩ <;> rcases hn with hn | ⟨hn,hnt⟩
    · simp [h] at hn
    · simp [h] at hn
    · simp [h] at hn
    · exact ih ht hnt

lemma primitive_positive_or_neg {n : ℕ} {s : Fin n → ℤ} (h : primitive n s) :
    positive n s ∨ positive n (-s) := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with h | h | ⟨h,ht⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (by simp [h]))
    · rcases ih ht with hp | hp
      · exact Or.inl (Or.inr ⟨h,hp⟩)
      · exact Or.inr (Or.inr ⟨by simp [h],hp⟩)

lemma positive_parallel_eq {n : ℕ} {s t : Fin n → ℤ}
    (hs : positive n s) (ht : positive n t) {c : ℝ}
    (he : ∀ i, (s i : ℝ) = c*(t i : ℝ)) : s=t ∧ c=1 := by
  rcases primitive_parallel_scalar (positive_primitive hs) (positive_primitive ht) he with hc | hc
  · refine ⟨?_,hc⟩
    ext i
    exact_mod_cast (by simpa [hc] using he i : (s i : ℝ)=(t i : ℝ))
  · have hh : s = -t := by
      ext i
      exact_mod_cast (by simpa [hc] using he i : (s i : ℝ) = -(t i : ℝ))
    exact (positive_not_neg ht (hh ▸ hs)).elim

end
end Auxiliary
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Curvature -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uV uI

namespace AsymptoticallyMinimalLittlewood
namespace Curvature
noncomputable section
open scoped BigOperators Topology
open Filter

lemma separating_kernel {V : Type uV} [AddCommGroup V] [Module ℝ V]
    (f g : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hfg : ∀ c : ℝ, g ≠ c • f) :
    ∃ x, f x = 0 ∧ g x ≠ 0 := by
  obtain ⟨e,he⟩ : ∃ e, f e ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  by_contra h
  push Not at h
  apply hfg (g e/f e)
  ext x
  have hz : f (x-(f x/f e) • e) = 0 := by simp [he]
  have hg := h (x-(f x/f e) • e) hz
  simp only [map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul] at hg ⊢
  field_simp [he] at hg ⊢
  nlinarith

lemma exists_generic {I : Type uI} {V : Type uV} [Finite I] [AddCommGroup V] [Module ℝ V]
    (f : I → V →ₗ[ℝ] ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  apply Module.Dual.exists_forall_ne_zero_of_forall_exists
  intro i
  by_contra hn
  push Not at hn
  exact hf i (LinearMap.ext hn)

lemma exists_kernel_vectors {I : Type uI} {V : Type uV} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℝ V] (f : I → V →ₗ[ℝ] ℝ)
    (hf : ∀ i, f i ≠ 0) (hpair : ∀ i j, i ≠ j → ∀ c : ℝ, f i ≠ c • f j) :
    ∃ b : I → V, (∀ i, f i (b i) = 0) ∧ (∀ i j, i ≠ j → f i (b j) ≠ 0) := by
  have h (j : I) : ∃ x, f j x=0 ∧ ∀ i, i ≠ j → f i x ≠ 0 := by
    let J := {i : I // i ≠ j}
    obtain ⟨x,hx,hall⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (LinearMap.ker (f j)) (fun i : J ↦ f i.val) (by
        intro i
        obtain ⟨y,hy,hy'⟩ := separating_kernel (f j) (f i.val) (hf j) (hpair _ _ i.property)
        exact ⟨y,hy,hy'⟩)
    exact ⟨x,hx,fun i hi ↦ hall ⟨i,hi⟩⟩
  choose b hb hc using h
  exact ⟨b,hb,fun i j hij ↦ hc j i hij⟩

/-- Given any prescribed positive factors A_i, the products of curvatures
can be made simultaneously (1±delta) tau A_i, with all curvatures nonzero.
The theorem is used with A_i=|c_i|^2/rho_i. -/
theorem determinant_tuning {I : Type uI} {V : Type uV} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : I → V →ₗ[ℝ] ℝ) (hf : ∀ i, f i ≠ 0)
    (hpair : ∀ i j, i ≠ j → ∀ c : ℝ, f i ≠ c • f j)
    (A : I → ℝ) (hA : ∀ i, 0 < A i) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ b : I → V,
      (∀ i j, f i (b j) ≠ 0) ∧
      ∀ i, (1-δ)*τ*A i ≤ ∏ j, |f i (b j)| ∧
        (∏ j, |f i (b j)|) ≤ (1+δ)*τ*A i := by
  obtain ⟨b0,hb0,hb0'⟩ := exists_kernel_vectors f hf hpair
  obtain ⟨e,he⟩ := exists_generic f hf
  let P0 (i : I) : ℝ := ∏ j ∈ Finset.univ.erase i, |f i (b0 j)|
  have hP0 (i : I) : 0 < P0 i := by
    apply Finset.prod_pos
    intro j hj
    exact abs_pos.mpr (hb0' i j (Finset.ne_of_mem_erase hj).symm)
  let b1 (i : I) : V := (A i/(f i e*P0 i)) • e
  have hb1 (i : I) : f i (b1 i) = A i/P0 i := by
    dsimp [b1]
    rw [map_smul, smul_eq_mul]
    field_simp [he i, (hP0 i).ne']
  let b (t : ℝ) (j : I) : V := b0 j+t • b1 j
  let P (i : I) (t : ℝ) : ℝ := |f i (b1 i)| * ∏ j ∈ Finset.univ.erase i, |f i (b t j)|
  have hP (i : I) : Continuous (P i) := by
    dsimp [P,b]
    have hh := (f i).continuous_of_finiteDimensional
    fun_prop
  have hPzero (i : I) : P i 0 = A i := by
    dsimp [P,b]
    simp only [zero_smul, add_zero, hb1]
    rw [abs_of_pos (div_pos (hA i) (hP0 i))]
    change A i/P0 i*P0 i = A i
    exact div_mul_cancel₀ _ (hP0 i).ne'
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |P i t-A i| < δ*A i := by
    rw [Filter.eventually_all]
    intro i
    have hh := (hP i).continuousAt.eventually (Metric.ball_mem_nhds (P i 0) (mul_pos hδ (hA i)))
    simpa [Metric.mem_ball, Real.dist_eq, hPzero] using hh
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let τ : ℝ := ε/2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hd : dist τ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
    dsimp [τ]
    linarith
  have hcl := hball hd
  have hprod (i : I) : (∏ j, |f i (b τ j)|) = τ*P i τ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp [b,P]
    rw [map_add, hb0, zero_add, map_smul, smul_eq_mul, abs_mul, abs_of_pos hτ]
    ring
  have hpos (i : I) : 0 < ∏ j, |f i (b τ j)| := by
    rw [hprod]
    apply mul_pos hτ
    have hh := (abs_lt.mp (hcl i)).1
    nlinarith [hA i]
  refine ⟨τ,hτ,b τ,?_,?_⟩
  · intro i j hz
    have hh : (∏ j, |f i (b τ j)|) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz])
    linarith [hpos i]
  · intro i
    rw [hprod]
    have hp := abs_lt.mp (hcl i)
    constructor <;> nlinarith [mul_pos hτ (sub_pos.mpr hp.2),
      mul_pos hτ (sub_pos.mpr hp.1)]

end
end Curvature
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Cutoff -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

/-! Smooth cutoffs of nearly full squared mass, required by both the spreading
and sampling constructions. -/
namespace AsymptoticallyMinimalLittlewood
namespace Cutoff
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff

lemma bump_mass (g : ContDiffBump (0 : ℝ)) :
    2*g.rIn ≤ ∫ x : ℝ, g x ^ 2 := by
  have hs : HasCompactSupport (fun x : ℝ ↦ g x ^ 2) := by
    simpa only [pow_two, Pi.mul_def] using
      (g.hasCompactSupport.mul_right (f' := (g : ℝ → ℝ)))
  have hi : Integrable (fun x : ℝ ↦ g x ^ 2) :=
    ((show ContDiff ℝ ∞ g from g.contDiff).continuous.pow 2).integrable_of_hasCompactSupport hs
  have hmono : (∫ x in Icc (-g.rIn) g.rIn, g x ^ 2) ≤ ∫ x : ℝ, g x ^ 2 :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall (fun x ↦ sq_nonneg _))
  have hone : (∫ x in Icc (-g.rIn) g.rIn, g x ^ 2) = 2*g.rIn := by
    calc
      _ = ∫ _ : ℝ in Icc (-g.rIn) g.rIn, (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        have hx' : x ∈ Metric.closedBall (0 : ℝ) g.rIn := by
          simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hx
        simp only [g.one_of_mem_closedBall hx', one_pow]
      _ = 2*g.rIn := by
        simp [sub_neg_eq_add, g.rIn_pos.le]
        ring
  rwa [hone] at hmono

theorem unit_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∃ α : ℝ, 0 < α ∧ α < 1/2 ∧ tsupport g ⊆ Icc (-α) α) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      1-ε < ∫ x : ℝ, g x ^ 2 := by
  obtain ⟨a,ha0,ha1⟩ := exists_between (show max (0:ℝ) ((1-ε)/2) < 1/2 by
    rw [max_lt_iff]; constructor <;> linarith)
  have ha : 0<a := lt_of_le_of_lt (le_max_left _ _) ha0
  have ham : (1-ε)/2<a := lt_of_le_of_lt (le_max_right _ _) ha0
  obtain ⟨b,hab,hb⟩ := exists_between ha1
  let g : ContDiffBump (0 : ℝ) := ⟨a,b,ha,hab⟩
  refine ⟨g,g.contDiff,g.hasCompactSupport,⟨b,ha.trans hab,hb,?_⟩,
    fun x ↦ ⟨g.nonneg,g.le_one⟩,?_⟩
  · rw [g.tsupport_eq]
    intro x hx
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_le, g] using hx
  · have h := bump_mass g
    change 2*a ≤ _ at h
    linarith

end
end Cutoff
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Gaussian -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

namespace AsymptoticallyMinimalLittlewood
noncomputable section

open MeasureTheory Complex Real FourierTransform Filter Topology
open scoped FourierTransform SchwartzMap ContDiff

theorem integral_schwartz_mul_gaussian
    (f : 𝓢(ℝ, ℂ)) {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 +
      2 * Real.pi * c * (x : ℂ))) =
    1 / b ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
      Complex.exp (-Real.pi / b * ((ξ : ℂ) + Complex.I * c) ^ 2) := by
  have hG : Integrable (fun x : ℝ ↦
      Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 + 2 * Real.pi * c * (x : ℂ))) := by
    have hp : 0 < ((Real.pi : ℂ) * b).re := by
      simpa using mul_pos Real.pi_pos hb
    simpa only [neg_mul, add_zero] using
      integrable_cexp_quadratic hp (2 * Real.pi * c) 0
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner
    (𝓕⁻ f : 𝓢(ℝ, ℂ)).integrable hG
  have heq : (∫ x : ℝ, (𝓕 (𝓕⁻ f : 𝓢(ℝ, ℂ))) x *
      Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 + 2 * Real.pi * c * (x : ℂ))) =
      ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
        (𝓕 (fun x : ℝ ↦ Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 +
          2 * Real.pi * c * (x : ℂ)))) ξ := by
    simpa only [flip_innerₗ, smul_eq_mul] using! h
  rw [FourierTransform.fourier_fourierInv_eq] at heq
  rw [heq, fourier_gaussian_pi' hb c]
  simp_rw [← mul_assoc, mul_comm ((𝓕⁻ f : 𝓢(ℝ, ℂ)) _) (1 / b ^ (1 / 2 : ℂ)), mul_assoc]
  exact integral_const_mul _ _

/-- The damping kernel has modulus at most one on the closed right half-plane. -/
theorem norm_damped_quadratic_le_one {b : ℂ} (hb : 0 ≤ b.re) (u x : ℝ) :
    ‖Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 -
      2 * Real.pi * Complex.I * u * x)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-Real.pi * b * (x : ℂ) ^ 2 -
      2 * Real.pi * Complex.I * u * x).re = -Real.pi * b.re * x ^ 2 := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [hre]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hb) (sq_nonneg _)

/-- The Fourier-side Gaussian also has modulus at most one. -/
theorem norm_damped_fourier_le_one {b : ℂ} (hb : 0 ≤ b.re) (y : ℝ) :
    ‖Complex.exp (-Real.pi / b * (y : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-Real.pi / b * (y : ℂ) ^ 2).re =
      -Real.pi * (b.re / Complex.normSq b) * y ^ 2 := by
    simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, pow_two,
      Complex.inv_re]
  rw [hre]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
      (div_nonneg hb (Complex.normSq_nonneg _))) (sq_nonneg _)

theorem integral_schwartz_mul_gaussian_boundary
    (f : 𝓢(ℝ, ℂ)) {b : ℂ} (hb : 0 ≤ b.re) (hb0 : b ≠ 0) (u : ℝ) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 -
      2 * Real.pi * Complex.I * u * x)) =
    1 / b ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
      Complex.exp (-Real.pi / b * ((ξ : ℂ) + u) ^ 2) := by
  let bn : ℕ → ℂ := fun n ↦ b + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hbn (n : ℕ) : 0 < (bn n).re := by
    dsimp [bn]
    simpa using add_pos_of_nonneg_of_pos hb (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hbnlim : Filter.Tendsto bn Filter.atTop (𝓝 b) := by
    have hz := Complex.continuous_ofReal.tendsto 0 |>.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [bn] using tendsto_const_nhds.add hz
  have hblim : b ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : b.im = 0
    · left
      have hr : b.re ≠ 0 := by
        intro hr
        exact hb0 (Complex.ext hr h)
      exact lt_of_le_of_ne hb (Ne.symm hr)
    · exact Or.inr h
  have hcpow : Filter.Tendsto (fun n ↦ 1 / (bn n) ^ (1 / 2 : ℂ))
      Filter.atTop (𝓝 (1 / b ^ (1 / 2 : ℂ))) := by
    exact tendsto_const_nhds.div
      (continuousAt_cpow_const hblim |>.tendsto.comp hbnlim)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hb0))
  have hl : Filter.Tendsto
      (fun n ↦ ∫ x : ℝ, f x * Complex.exp (-Real.pi * bn n * (x : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * u * x)) Filter.atTop
      (𝓝 (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * (x : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * u * x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    · intro n
      apply Continuous.aestronglyMeasurable
      fun_prop
    · exact f.integrable.norm
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_damped_quadratic_le_one (hbn n).le u x)
    · filter_upwards with x
      exact tendsto_const_nhds.mul
        (Complex.continuous_exp.tendsto _ |>.comp
          (((tendsto_const_nhds.mul hbnlim).mul tendsto_const_nhds).sub
            tendsto_const_nhds))
  have hr : Filter.Tendsto
      (fun n ↦ ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
        Complex.exp (-Real.pi / bn n * ((ξ : ℂ) + u) ^ 2)) Filter.atTop
      (𝓝 (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
        Complex.exp (-Real.pi / b * ((ξ : ℂ) + u) ^ 2))) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖)
    · intro n
      apply Continuous.aestronglyMeasurable
      fun_prop
    · exact (𝓕⁻ f : 𝓢(ℝ, ℂ)).integrable.norm
    · intro n
      filter_upwards with ξ
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      simpa only [Complex.ofReal_add] using norm_damped_fourier_le_one (hbn n).le (ξ + u)
    · filter_upwards with ξ
      exact tendsto_const_nhds.mul
        (Complex.continuous_exp.tendsto _ |>.comp
          ((tendsto_const_nhds.div hbnlim hb0).mul tendsto_const_nhds))
  have heq (n : ℕ) :
      (∫ x : ℝ, f x * Complex.exp (-Real.pi * bn n * (x : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * u * x)) =
      1 / (bn n) ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
        Complex.exp (-Real.pi / bn n * ((ξ : ℂ) + u) ^ 2) := by
    convert integral_schwartz_mul_gaussian f (hbn n) (-Complex.I * u) using 1 <;>
      simp [← mul_assoc, sub_eq_add_neg]
  exact tendsto_nhds_unique hl ((hcpow.mul hr).congr' (Filter.Eventually.of_forall (fun n ↦ (heq n).symm)))

def realPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

@[simp] theorem norm_realPhase (x : ℝ) : ‖realPhase x‖ = 1 := by
  simp [realPhase, Complex.norm_exp, Complex.mul_re]

/-- Multiplication by a continuous real phase preserves integrability. -/
theorem integrable_schwartz_phase (f : 𝓢(ℝ, ℂ)) (p : ℝ → ℝ)
    (hp : Continuous p) : Integrable (fun x ↦ f x * realPhase (p x)) := by
  apply f.integrable.norm.mono'
  · apply Continuous.aestronglyMeasurable
    unfold realPhase
    exact f.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hp)))
  · filter_upwards with x
    simp

/-- Quadratic Fourier identity with an undamped, nonzero real curvature. -/
theorem integral_schwartz_quadratic_exact (f : 𝓢(ℝ, ℂ))
    {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    (∫ x : ℝ, f x * realPhase (Real.pi * t * x ^ 2 - 2 * Real.pi * u * x)) =
    1 / (-Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) *
      ∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (-Real.pi / t * (ξ + u) ^ 2) := by
  have hb0 : -Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
  have hb : 0 ≤ (-Complex.I * (t : ℂ)).re := by simp
  convert integral_schwartz_mul_gaussian_boundary f hb hb0 u using 1
  · apply integral_congr_ae
    filter_upwards with x
    congr 1
    unfold realPhase
    congr 1
    push_cast
    ring
  · congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    congr 1
    unfold realPhase
    congr 1
    push_cast
    field_simp
    simp [Complex.I_sq]
    ring

/-- Fourier inversion specialized to the linear factor in the quadratic formula. -/
theorem integral_schwartz_inverse_linear (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (-2 * Real.pi * ξ * x)) = f x := by
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x)
    (show (𝓕 (𝓕⁻ f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = f from
      FourierTransform.fourier_fourierInv_eq f)
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [smul_eq_mul, realPhase, mul_comm]

/-- The remaining quadratic Fourier multiplier differs from one by at most
π ξ² / |t|, uniformly in the stationary point. -/
theorem norm_quadratic_multiplier_sub_one {t : ℝ} (ξ : ℝ) :
    ‖realPhase (-Real.pi / t * ξ ^ 2) - 1‖ ≤ Real.pi / |t| * ξ ^ 2 := by
  calc
    _ ≤ ‖-Real.pi / t * ξ ^ 2‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg ξ)]

@[simp] theorem realPhase_add (x y : ℝ) :
    realPhase (x + y) = realPhase x * realPhase y := by
  simp [realPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem uniform_quadratic_error (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    ∃ E : ℂ,
      ‖E‖ ≤ Real.pi / |t| * (∫ ξ : ℝ, ξ ^ 2 * ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖) ∧
      (∫ x : ℝ, f x * realPhase (Real.pi * t * x ^ 2 - 2 * Real.pi * u * x)) =
        (1 / (-Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) *
          realPhase (-Real.pi / t * u ^ 2)) * (f (u / t) + E) := by
  let p : ℝ → ℝ := fun ξ ↦ -2 * Real.pi * ξ * (u / t)
  let q : ℝ → ℝ := fun ξ ↦ -Real.pi / t * ξ ^ 2
  let d : ℝ → ℂ := fun ξ ↦ (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (p ξ) * (realPhase (q ξ) - 1)
  have hp : Continuous p := by unfold p; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have hl := integrable_schwartz_phase (𝓕⁻ f : 𝓢(ℝ, ℂ)) p hp
  have ht' := integrable_schwartz_phase (𝓕⁻ f : 𝓢(ℝ, ℂ)) (fun ξ ↦ p ξ + q ξ) (hp.add hq)
  have hd : Integrable d := by
    convert ht'.sub hl using 1
    ext ξ
    simp only [d, realPhase_add, Pi.sub_apply]
    ring
  refine ⟨∫ ξ, d ξ, ?_, ?_⟩
  · have hm : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖) := by
      have h : Integrable (fun ξ : ℝ ↦ ‖ξ‖ ^ 2 * ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖) :=
        (𝓕⁻ f : 𝓢(ℝ, ℂ)).integrable_pow_mul volume 2
      simpa only [Real.norm_eq_abs, sq_abs] using h
    calc
      ‖∫ ξ, d ξ‖ ≤ ∫ ξ, ‖d ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (Real.pi / |t|) * (ξ ^ 2 * ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖) := by
        apply integral_mono hd.norm (hm.const_mul _)
        intro ξ
        simp only [d, norm_mul, norm_realPhase, mul_one]
        calc
          _ ≤ ‖(𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ‖ * (Real.pi / |t| * ξ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_quadratic_multiplier_sub_one ξ) (norm_nonneg _)
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  · have hlin : (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (p ξ)) = f (u / t) :=
      integral_schwartz_inverse_linear f (u / t)
    have hsum : (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (p ξ + q ξ)) =
        f (u / t) + ∫ ξ, d ξ := by
      rw [← hlin, ← integral_add hl hd]
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [d, realPhase_add]
      ring
    have hphase (ξ : ℝ) :
        realPhase (-Real.pi / t * (ξ + u) ^ 2) =
          realPhase (-Real.pi / t * u ^ 2) * realPhase (p ξ + q ξ) := by
      rw [← realPhase_add]
      congr 1
      dsimp [p, q]
      ring
    rw [integral_schwartz_quadratic_exact f ht u]
    simp_rw [hphase]
    have hi : (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ *
          (realPhase (-Real.pi / t * u ^ 2) * realPhase (p ξ + q ξ))) =
        realPhase (-Real.pi / t * u ^ 2) *
          (∫ ξ : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) ξ * realPhase (p ξ + q ξ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      ring
    rw [hi, hsum]
    ring

/-- The argument of the nonzero imaginary curvature, on the principal branch. -/
theorem arg_negative_imaginary {t : ℝ} (ht : t ≠ 0) :
    Complex.arg (-Complex.I * (t : ℂ)) = -Real.sign t * Real.pi / 2 := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have heq : -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.arg_mul_real (neg_pos.mpr ht), Complex.arg_I,
      Real.sign_of_neg ht]
    ring
  · rw [Complex.arg_mul_real ht, Complex.arg_neg_I, Real.sign_of_pos ht]
    ring

theorem quadratic_prefactor_eq {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    (1 / (-Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        realPhase (-Real.pi / t * u ^ 2) =
      realPhase (Real.pi * Real.sign t / 4 - Real.pi * u ^ 2 / t) /
        (Real.sqrt |t| : ℂ) := by
  have he : -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  rw [one_div, ← Complex.cpow_neg, he, Complex.cpow_ofReal]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_neg (abs_nonneg t), ← Real.sqrt_eq_rpow, arg_negative_imaginary ht]
  have harg : (-Real.sign t * Real.pi / 2) * (-(1 / 2)) =
      Real.pi * Real.sign t / 4 := by ring
  rw [harg]
  have hphase (x : ℝ) : (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I = realPhase x := by
    unfold realPhase
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hphase]
  rw [mul_assoc, ← realPhase_add]
  have heq : Real.pi * Real.sign t / 4 + -Real.pi / t * u ^ 2 =
      Real.pi * Real.sign t / 4 - Real.pi * u ^ 2 / t := by ring
  rw [heq]
  push_cast
  ring

theorem uniform_quadratic_integration (g : ℝ → ℂ) (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {β : ℝ} (hβ : β ≠ 0) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∃ E : ℂ,
      ‖E‖ ≤ (Real.pi / |β| * (∫ ξ : ℝ, ξ ^ 2 *
        ‖(𝓕⁻ (hg.toSchwartzMap hgs) : 𝓢(ℝ, ℂ)) ξ‖)) / T ∧
      (∫ x : ℝ, g x * realPhase (2 * Real.pi * (T * β * x ^ 2 / 2 - u * x))) =
        (realPhase (2 * Real.pi * (Real.sign β / 8 - u ^ 2 / (2 * T * β))) /
          (Real.sqrt (T * |β|) : ℂ)) * (g (u / (T * β)) + E) := by
  obtain ⟨E, hE, hEq⟩ := uniform_quadratic_error (hg.toSchwartzMap hgs)
    (mul_ne_zero hT.ne' hβ) u
  refine ⟨E, ?_, ?_⟩
  · convert hE using 1
    rw [abs_mul, abs_of_pos hT]
    ring
  · rw [quadratic_prefactor_eq (mul_ne_zero hT.ne' hβ)] at hEq
    have hs : Real.sign (T * β) = Real.sign β := by
      rcases lt_or_gt_of_ne hβ with hβ | hβ
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hβ), Real.sign_of_neg hβ]
      · rw [Real.sign_of_pos (mul_pos hT hβ), Real.sign_of_pos hβ]
    have hnorm : |T * β| = T * |β| := by rw [abs_mul, abs_of_pos hT]
    simp only [hs, hnorm, HasCompactSupport.toSchwartzMap] at hEq
    convert hEq using 1
    · apply integral_congr_ae
      filter_upwards with x
      congr 2
      ring
    · congr 2
      congr 1
      ring

end
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.QuadraticTail -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uI uZ

namespace AsymptoticallyMinimalLittlewood
namespace QuadraticTail
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped BigOperators ContDiff

def phase (t u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2*Real.pi*(t*x^2/2-u*x) : ℝ))

def amp (g : ℝ → ℂ) (t u : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  g x / ((t*x-u : ℝ) : ℂ)^k

def osc (g : ℝ → ℂ) (t u : ℝ) (k : ℕ) : ℂ :=
  ∫ x : ℝ, amp g t u k x * phase t u x

lemma phase_norm (t u x : ℝ) : ‖phase t u x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

lemma phase_smooth (t u : ℝ) : ContDiff ℝ ∞ (phase t u) := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ ↦ 2*Real.pi*(t*x^2/2-u*x)) := by fun_prop
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ Complex.I)).mul
    (Complex.ofRealCLM.contDiff.comp hc)).cexp

lemma phase_deriv (t u x : ℝ) : HasDerivAt (phase t u)
    (2*Real.pi*Complex.I*((t*x-u : ℝ) : ℂ)*phase t u x) x := by
  have hr : HasDerivAt (fun y : ℝ ↦ 2*Real.pi*(t*y^2/2-u*y))
      (2*Real.pi*(t*x-u)) x := by
    convert (((((hasDerivAt_id x).pow 2).const_mul t).div_const 2).sub
      ((hasDerivAt_id x).const_mul u)).const_mul (2*Real.pi) using 1 <;> first | rfl | (dsimp; ring)
  have hh := (hr.ofReal_comp.const_mul Complex.I).cexp
  change HasDerivAt (phase t u) _ x at hh
  convert hh using 1
  dsimp only [phase]
  push_cast
  ring

lemma amp_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (t u : ℝ) (k : ℕ)
    (havoid : ∀ x ∈ tsupport g, t*x-u ≠ 0) : ContDiff ℝ ∞ (amp g t u k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : t*x-u = 0
  · have hx : x ∉ tsupport g := fun hx ↦ havoid x hx h
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) x).congr_of_eventuallyEq
    filter_upwards [hx] with y hy
    simp [amp, hy]
  · have hr : ContDiff ℝ ∞ (fun y : ℝ ↦ t*y-u) := by fun_prop
    have hd : ContDiff ℝ ∞ (fun y : ℝ ↦ ((t*y-u : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hr
    simpa only [amp, div_eq_mul_inv, Pi.inv_apply] using! hg.contDiffAt.mul
      ((hd.contDiffAt.pow k).inv (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h)))

lemma amp_support (g : ℝ → ℂ) (t u : ℝ) (k : ℕ) :
    tsupport (amp g t u k) ⊆ tsupport g := by
  apply closure_mono
  intro x hx
  change amp g t u k x ≠ 0 at hx
  change g x ≠ 0
  intro h
  exact hx (by simp [amp, h])

lemma amp_compact {g : ℝ → ℂ} (hg : HasCompactSupport g) (t u : ℝ) (k : ℕ) :
    HasCompactSupport (amp g t u k) :=
  hg.mono' ((subset_tsupport _).trans (amp_support g t u k))

lemma amp_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (t u : ℝ) (k : ℕ)
    (havoid : ∀ x ∈ tsupport g, t*x-u ≠ 0) (x : ℝ) :
    HasDerivAt (amp g t u (k+1))
      (amp (deriv g) t u (k+1) x - ((k+1 : ℕ) : ℂ)*(t : ℂ)*amp g t u (k+2) x) x := by
  by_cases h : t*x-u = 0
  · have hx : x ∉ tsupport g := fun hx ↦ havoid x hx h
    have hz : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hd : deriv g x = 0 := by
      exact (hz.hasDerivAt_iff.mpr (hasDerivAt_const x (0 : ℂ))).deriv
    simp only [amp, hd, h, Complex.ofReal_zero, zero_pow (by omega : k+1 ≠ 0),
      zero_pow (by omega : k+2 ≠ 0), div_zero, mul_zero, sub_zero]
    apply (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [amp, hy]
  · have hd : HasDerivAt (fun y : ℝ ↦ ((t*y-u : ℝ) : ℂ)) (t : ℂ) x := by
      simpa using (((hasDerivAt_id x).const_mul t).sub_const u).ofReal_comp
    have hh := (hg.differentiable (by norm_num) x).hasDerivAt.div (hd.pow (k+1))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h))
    change HasDerivAt (amp g t u (k+1)) _ x at hh
    convert hh using 1
    simp only [amp, Pi.pow_apply, Nat.add_sub_cancel]
    have hc : ((t*x-u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [show k+2=(k+1)+1 by omega, pow_succ, pow_succ]
    field_simp [hc]
    ring

lemma osc_integrable {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (t u : ℝ) (k : ℕ) (havoid : ∀ x ∈ tsupport g, t*x-u ≠ 0) :
    Integrable (fun x ↦ amp g t u k x * phase t u x) :=
  ((amp_smooth hgs t u k havoid).continuous.mul (phase_smooth t u).continuous).integrable_of_hasCompactSupport
    ((amp_compact hg t u k).mul_right)

lemma osc_parts {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (t u : ℝ) (k : ℕ) (havoid : ∀ x ∈ tsupport g, t*x-u ≠ 0) :
    (2*Real.pi*Complex.I)*osc g t u k =
      -(osc (deriv g) t u (k+1) - ((k+1 : ℕ) : ℂ)*(t : ℂ)*osc g t u (k+2)) := by
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hgs).2
  have havd : ∀ x ∈ tsupport (deriv g), t*x-u ≠ 0 :=
    fun x hx ↦ havoid x (tsupport_deriv_subset hx)
  have hi1 := osc_integrable hg hgs t u k havoid
  have hi2 := osc_integrable hg.deriv hgd t u (k+1) havd
  have hi3 := osc_integrable hg hgs t u (k+2) havoid
  have hprod (x : ℝ) : amp g t u (k+1) x *
      (2*Real.pi*Complex.I*((t*x-u : ℝ) : ℂ)*phase t u x) =
      (2*Real.pi*Complex.I)*(amp g t u k x*phase t u x) := by
    by_cases h : t*x-u=0
    · have hx : g x=0 := Function.notMem_support.mp (fun hx ↦ havoid x (subset_tsupport _ hx) h)
      simp [amp, hx]
    · dsimp [amp]
      have hc : ((t*x-u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      rw [pow_succ]
      field_simp [hc]
  have hprod2 (x : ℝ) : (amp (deriv g) t u (k+1) x -
      ((k+1 : ℕ) : ℂ)*(t : ℂ)*amp g t u (k+2) x)*phase t u x =
      amp (deriv g) t u (k+1) x*phase t u x -
      (((k+1 : ℕ) : ℂ)*(t : ℂ))*(amp g t u (k+2) x*phase t u x) := by ring
  have hh := MeasureTheory.integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℂ)
    (fun x _ ↦ amp_deriv hgs t u k havoid x)
    (fun x _ ↦ phase_deriv t u x)
    (show Integrable (fun x ↦ amp g t u (k+1) x *
      (2*Real.pi*Complex.I*((t*x-u : ℝ) : ℂ)*phase t u x)) volume by
      simp_rw [hprod]; exact hi1.const_mul _)
    (show Integrable (fun x ↦ (amp (deriv g) t u (k+1) x -
      ((k+1 : ℕ) : ℂ)*(t : ℂ)*amp g t u (k+2) x)*phase t u x) volume by
      simp_rw [hprod2]; exact hi2.sub (hi3.const_mul _))
    (osc_integrable hg hgs t u (k+1) havoid)
  change (∫ x : ℝ, amp g t u (k+1) x *
      (2*Real.pi*Complex.I*((t*x-u : ℝ) : ℂ)*phase t u x)) =
    -(∫ x : ℝ, (amp (deriv g) t u (k+1) x -
      ((k+1 : ℕ) : ℂ)*(t : ℂ)*amp g t u (k+2) x)*phase t u x) at hh
  simp_rw [hprod, hprod2] at hh
  rw [integral_const_mul, integral_sub hi2 (hi3.const_mul _), integral_const_mul] at hh
  exact hh

lemma osc_bound_zero {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    {c M : ℝ} (hc : 0 < c) (hM : 0 < M) (t u : ℝ) (k : ℕ)
    (hsep : ∀ x ∈ tsupport g, c*M ≤ |t*x-u|) :
    M^k * ‖osc g t u k‖ ≤ (∫ x : ℝ, ‖g x‖) / c^k := by
  have hav : ∀ x ∈ tsupport g, t*x-u ≠ 0 := by
    intro x hx hz
    have := hsep x hx
    rw [hz, abs_zero] at this
    nlinarith [mul_pos hc hM]
  have hi := osc_integrable hg hgs t u k hav
  have hpoint (x : ℝ) : M^k * ‖amp g t u k x*phase t u x‖ ≤ ‖g x‖ / c^k := by
    by_cases hx : g x=0
    · simp [amp, hx]
    · have hx' := subset_tsupport g hx
      have hz : 0 < |t*x-u| := lt_of_lt_of_le (mul_pos hc hM) (hsep x hx')
      rw [norm_mul, phase_norm, mul_one, amp, norm_div, norm_pow, Complex.norm_real]
      rw [Real.norm_eq_abs, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hz _) (pow_pos hc _)]
      have hp := pow_le_pow_left₀ (le_of_lt (mul_pos hc hM)) (hsep x hx') k
      rw [mul_pow] at hp
      nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (g x))]
  calc
    M^k * ‖osc g t u k‖ ≤ M^k * ∫ x : ℝ, ‖amp g t u k x*phase t u x‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hM.le _)
    _ = ∫ x : ℝ, M^k * ‖amp g t u k x*phase t u x‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ x : ℝ, ‖g x‖ / c^k := integral_mono (hi.norm.const_mul _)      ((hgs.continuous.norm.integrable_of_hasCompactSupport hg.norm).div_const _) hpoint
    _ = (∫ x : ℝ, ‖g x‖) / c^k := integral_div _ _

/-- Uniform repeated nonstationary integration by parts, with the support condition
on the actual amplitude. The parameters may vary, but c and B stay fixed. -/
theorem polynomial_decay (l : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∀ (g : ℝ → ℂ), HasCompactSupport g → ContDiff ℝ ∞ g → ∀ k : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u M : ℝ), 0 < M → |t| ≤ B*M →
      (∀ x ∈ tsupport g, c*M ≤ |t*x-u|) → M^(k+l)*‖osc g t u k‖ ≤ C := by
  induction l with
  | zero =>
      intro g hg hgs k
      refine ⟨(∫ x : ℝ, ‖g x‖)/c^k, div_nonneg (integral_nonneg (fun x ↦ norm_nonneg _))
        (pow_nonneg hc.le _), ?_⟩
      intro t u M hM ht hs
      simpa using osc_bound_zero hg hgs hc hM t u k hs
  | succ l ih =>
      intro g hg hgs k
      have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hgs).2
      obtain ⟨C1, hC1, h1⟩ := ih (deriv g) hg.deriv hgd (k+1)
      obtain ⟨C2, hC2, h2⟩ := ih g hg hgs (k+2)
      refine ⟨(C1+(k+1)*B*C2)/(2*Real.pi), by positivity, ?_⟩
      intro t u M hM ht hs
      have hav : ∀ x ∈ tsupport g, t*x-u ≠ 0 := by
        intro x hx hz
        have := hs x hx
        rw [hz, abs_zero] at this
        nlinarith [mul_pos hc hM]
      have hs' : ∀ x ∈ tsupport (deriv g), c*M ≤ |t*x-u| :=
        fun x hx ↦ hs x (tsupport_deriv_subset hx)
      have hh1 := h1 t u M hM ht hs'
      have hh2 := h2 t u M hM ht hs
      have hnorm : (2*Real.pi)*‖osc g t u k‖ ≤
          ‖osc (deriv g) t u (k+1)‖+(k+1)*|t| * ‖osc g t u (k+2)‖ := by
        have he := congrArg norm (osc_parts hg hgs t u k hav)
        have htriangle := norm_sub_le (osc (deriv g) t u (k+1))
          (((k+1 : ℕ) : ℂ)*(t : ℂ)*osc g t u (k+2))
        simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast] at he htriangle
        push_cast at he htriangle
        linarith
      have hterm : M^(k+l+1)*|t| * ‖osc g t u (k+2)‖ ≤ B*C2 := by
        calc
          _ ≤ M^(k+l+1)*(B*M)*‖osc g t u (k+2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (pow_nonneg hM.le _)) (norm_nonneg _)
          _ = B*(M^(k+2+l)*‖osc g t u (k+2)‖) := by
            rw [show k+2+l=(k+l+1)+1 by omega, pow_succ]; ring
          _ ≤ B*C2 := mul_le_mul_of_nonneg_left hh2 hB
      rw [le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
      have hp := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hM.le (k+l+1))
      have hk : (0:ℝ) ≤ k+1 := by positivity
      have hterm' := mul_le_mul_of_nonneg_left hterm hk
      have e1 : k+1+l=k+l+1 := by omega
      rw [e1] at hh1
      have e2 : k+(l+1)=k+l+1 := by omega
      rw [e2]
      nlinarith only [hp, hh1, hterm']

/-- Off-box decay in precisely the regime used to truncate the spread spectrum. -/
theorem offbox_decay {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    {α β : ℝ} (hα : 0 ≤ α) (hα' : α < 1/2) (hβ : β ≠ 0)
    (hsupp : tsupport g ⊆ Set.Icc (-α) α) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T w : ℝ, 0 < T → T*|β|/2 < |w| →
      (T+|w|)^l * ‖∫ x : ℝ, g x*phase (T*β) w x‖ ≤ C := by
  let c : ℝ := (1-2*α)/(1+2/|β|)
  have hb : 0 < |β| := abs_pos.mpr hβ
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨C,hC,htail⟩ := polynomial_decay l c |β| hc (abs_nonneg _) g hg hgs 0
  refine ⟨C,hC,?_⟩
  intro T w hT hw
  have hM : 0 < T+|w| := by positivity
  have ht : |T*β| ≤ |β| *(T+|w|) := by
    rw [abs_mul, abs_of_pos hT]; nlinarith [mul_nonneg (abs_nonneg β) (abs_nonneg w)]
  have hs : ∀ x ∈ tsupport g, c*(T+|w|) ≤ |T*β*x-w| := by
    intro x hx
    have hx' : |x| ≤ α := abs_le.mpr (hsupp hx)
    have h1 : c*(T+|w|) ≤ (1-2*α)*|w| := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+2/|β|)]
      have hw' : T ≤ 2*|w|/|β| := by rw [le_div_iff₀ hb]; linarith
      have hh := mul_le_mul_of_nonneg_left hw' (by linarith : 0 ≤ 1-2*α)
      convert add_le_add_right hh ((1-2*α)*|w|) using 1 <;> ring
    have hab : |T*β*x| ≤ T*|β| *α := by
      rw [abs_mul, abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_left hx' (by positivity)
    have htri : |w| ≤ |T*β*x-w| + |T*β*x| := by
      have hh := abs_add_le (w-T*β*x) (T*β*x)
      rw [sub_add_cancel, abs_sub_comm] at hh
      exact hh
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hw) hα
    linarith
  have hh := htail (T*β) w (T+|w|) hM ht hs
  simpa [osc, amp] using hh

lemma phase_fourier (t x : ℝ) (w : ℤ) :
    fourier (-w) (x : UnitAddCircle) * phase t 0 x = phase t w x := by
  rw [fourier_coe_apply, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cutoff_zero {g : ℝ → ℂ} {α x : ℝ}
    (hs : tsupport g ⊆ Set.Icc (-α) α) (hx : x ∉ Set.Icc (-α) α) : g x=0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))

def circleChirp (g : ℝ → ℂ) (t : ℝ) : UnitAddCircle → ℂ :=
  AddCircle.liftIoc 1 (-1/2) (fun x ↦ g x*phase t 0 x)

lemma circleChirp_continuous {g : ℝ → ℂ} (hg : Continuous g) {α : ℝ}
    (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α) (t : ℝ) :
    Continuous (circleChirp g t) := by
  apply AddCircle.liftIoc_continuous
  · have hleft : g (-1/2)=0 := cutoff_zero hs (by intro h; rcases h with ⟨h1,h2⟩; linarith)
    have hright : g (-1/2+1)=0 := cutoff_zero hs (by intro h; rcases h with ⟨h1,h2⟩; linarith)
    simp only [hleft,hright,zero_mul]
  · exact (hg.mul (phase_smooth t 0).continuous).continuousOn

lemma circleChirp_coefficient {g : ℝ → ℂ} {α : ℝ}
    (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α) (t : ℝ) (w : ℤ) :
    fourierCoeff (circleChirp g t) w = ∫ x : ℝ, g x*phase t w x := by
  rw [fourierCoeff_eq_intervalIntegral _ w (-1/2)]
  simp only [div_self (one_ne_zero : (1:ℝ) ≠ 0), one_smul]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ)≤ -1/2+1)]
  calc
    _ = ∫ x in Set.Ioc (-1/2:ℝ) (-1/2+1), g x*phase t w x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only [circleChirp]
      rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
      calc
        _ = g x*(fourier (-w) (x : UnitAddCircle)*phase t 0 x) := by ring
        _ = _ := by rw [phase_fourier]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : g x=0 := cutoff_zero hs (by
        intro ⟨hx1,hx2⟩
        apply hx
        constructor <;> linarith)
      rw [hz,zero_mul]

def latticeWeight (w : ℤ) : ℝ := 1/(1+|(w:ℝ)|)^2

lemma latticeWeight_pos (w : ℤ) : 0 < latticeWeight w := by
  dsimp [latticeWeight]
  positivity

lemma latticeWeight_summable : Summable latticeWeight := by
  have hn : Summable (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h
  have hpos : (fun n : ℕ ↦ latticeWeight (n : ℤ)) = (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    funext n
    simp [latticeWeight]
  have hneg : (fun n : ℕ ↦ latticeWeight (-(n : ℤ))) = (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    funext n
    simp [latticeWeight]
  exact Summable.of_nat_of_neg (hpos ▸ hn) (hneg ▸ hn)

noncomputable def box (T β : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊T*|β|/2⌋) ⌊T*|β|/2⌋

lemma mem_box (T β : ℝ) (w : ℤ) :
    w ∈ box T β ↔ |(w:ℝ)| ≤ T*|β|/2 := by
  rw [box, Finset.mem_Icc, ← abs_le, ← Int.cast_abs, ← Int.le_floor]

lemma box_card_le {T : ℝ} (hT : 0≤T) (β : ℝ) :
    ((box T β).card : ℝ) ≤ T*|β|+1 := by
  have hfloor : 0 ≤ ⌊T*|β|/2⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc := Int.card_Icc_of_le (-⌊T*|β|/2⌋) ⌊T*|β|/2⌋ (show -⌊T*|β|/2⌋ ≤ ⌊T*|β|/2⌋+1 by omega)
  have hcR : ((box T β).card : ℝ) = 2*(⌊T*|β|/2⌋ : ℝ)+1 := by
    simp only [box]
    exact_mod_cast (by omega : (Finset.Icc (-⌊T*|β|/2⌋) ⌊T*|β|/2⌋).card =
      (2*⌊T*|β|/2⌋+1 : ℤ))
  rw [hcR]
  linarith [Int.floor_le (T*|β|/2)]

/-- A summable majorant for the discarded one-dimensional Fourier tail.
This uses three integrations by parts (or n+2 for the stronger form), and
avoids an unjustified summation of stationary-phase errors. -/
theorem offbox_weighted {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {α : ℝ} (hα0 : 0≤α) (hα : α<1/2)
    (hs : tsupport g ⊆ Set.Icc (-α) α) {β : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, 1≤T → ∀ w : ℤ, w ∉ box T β →
      ‖∫ x : ℝ, g x*phase (T*β) w x‖ ≤ C / T^n * latticeWeight w := by
  obtain ⟨C,hC,hbound⟩ := offbox_decay hg hgs hα0 hα hβ hs (n+2)
  refine ⟨C,hC,?_⟩
  intro T hT w hw
  have hTpos : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hw' : T*|β|/2 < |(w:ℝ)| := lt_of_not_ge (by simpa only [← mem_box] using hw)
  have hb := hbound T w hTpos hw'
  have hp : T^n*(1+|(w:ℝ)|)^2 ≤ (T+|(w:ℝ)|)^(n+2) := by
    rw [pow_add]
    apply mul_le_mul
    · exact pow_le_pow_left₀ hTpos.le (le_add_of_nonneg_right (abs_nonneg _)) n
    · exact pow_le_pow_left₀ (by positivity) (by linarith : 1+|(w:ℝ)|≤T+|(w:ℝ)|) 2
    · positivity
    · positivity
  have hh : T^n*(1+|(w:ℝ)|)^2*‖∫ x : ℝ, g x*phase (T*β) w x‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hb
  dsimp only [latticeWeight]
  calc
    _ ≤ C/(T^n*(1+|(w:ℝ)|)^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hh])
    _ = _ := by rw [div_mul_eq_div_div]; ring

lemma circle_fourier_norm (w : ℤ) (z : UnitAddCircle) : ‖fourier w z‖=1 :=
  Circle.norm_coe _

/-- Uniform truncation from a summable majorant outside one finite box. -/
lemma fourier_truncation_error (f : C(UnitAddCircle,ℂ)) (S : Finset ℤ)
    (b : ℤ → ℝ) (hb : Summable b) (hb0 : ∀ w, 0≤b w)
    (hbound : ∀ w, w ∉ S → ‖fourierCoeff f w‖ ≤ b w) (z : UnitAddCircle) :
    ‖(∑ w ∈ S, fourierCoeff f w*fourier w z)-f z‖ ≤ ∑' w, b w := by
  classical
  have hcomp : Summable (fun w : {w : ℤ // w ∉ S} ↦ fourierCoeff f w.val) := by
    exact (hb.subtype _).of_norm_bounded (fun w ↦ hbound w.val w.property)
  have hh : Summable (fourierCoeff f) := (S.summable_compl_iff).mp hcomp
  have hs := has_pointwise_sum_fourier_series_of_summable hh z
  simp only [smul_eq_mul] at hs
  have hterm := hs.summable
  have he := hterm.sum_add_tsum_compl (s := S)
  rw [hs.tsum_eq] at he
  change (∑ w ∈ S, fourierCoeff f w*fourier w z) +
    (∑' w : {w : ℤ // w ∉ S}, fourierCoeff f w.val*fourier w.val z) = f z at he
  have heq : (∑ w ∈ S, fourierCoeff f w*fourier w z)-f z =
      -(∑' w : {w : ℤ // w ∉ S}, fourierCoeff f w.val*fourier w.val z) := by
    linear_combination he
  rw [heq, norm_neg]
  have hbc : Summable (fun w : {w : ℤ // w ∉ S} ↦ b w.val) := hb.subtype _
  calc
    _ ≤ ∑' w : {w : ℤ // w ∉ S}, b w.val := by
      apply ((hterm.subtype _).hasSum).norm_le_of_bounded hbc.hasSum
      intro w
      change ‖fourierCoeff f w.val * fourier w.val z‖ ≤ b w.val
      rw [norm_mul, circle_fourier_norm, mul_one]
      exact hbound w.val w.property
    _ ≤ ∑' w, b w := by
      exact hbc.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun w _ ↦ hb0 w) (fun _ ↦ le_rfl) hb

def rowTrunc (g : ℝ → ℂ) (T β : ℝ) (z : UnitAddCircle) : ℂ :=
  ∑ w ∈ box T β, (∫ x : ℝ, g x*phase (T*β) w x)*fourier w z

theorem rowTrunc_error {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {α : ℝ} (hα0 : 0≤α) (hα : α<1/2)
    (hs : tsupport g ⊆ Set.Icc (-α) α) {β : ℝ} (hβ : β ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, 1≤T → ∀ z : UnitAddCircle,
      ‖rowTrunc g T β z-circleChirp g (T*β) z‖ ≤ C/T := by
  obtain ⟨C,hC,hbound⟩ := offbox_weighted hg hgs hα0 hα hs hβ 1
  refine ⟨C*(∑' w, latticeWeight w),mul_nonneg hC (tsum_nonneg (fun w ↦ (latticeWeight_pos w).le)),?_⟩
  intro T hT z
  let f : C(UnitAddCircle,ℂ) := ⟨circleChirp g (T*β),circleChirp_continuous hgs.continuous hα hs _⟩
  have hf (w : ℤ) : fourierCoeff f w = ∫ x : ℝ, g x*phase (T*β) w x :=
    circleChirp_coefficient hα hs _ _
  have hh := fourier_truncation_error f (box T β) (fun w ↦ C/T*latticeWeight w)
    (latticeWeight_summable.mul_left (C/T))
    (fun w ↦ mul_nonneg (div_nonneg hC (by linarith)) (latticeWeight_pos w).le)
    (fun w hw ↦ by rw [hf]; simpa only [pow_one] using hbound T hT w hw) z
  change ‖(∑ w ∈ box T β, fourierCoeff f w*fourier w z)-f z‖ ≤ _ at hh
  simp only [hf, tsum_mul_left] at hh
  convert hh using 1 <;> (try dsimp [rowTrunc, f])
  ring

lemma circleChirp_norm {g : ℝ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (t : ℝ) (z : UnitAddCircle) : ‖circleChirp g t z‖ ≤ 1 := by
  dsimp [circleChirp, AddCircle.liftIoc, Function.comp_def, Set.domRestrict]
  rw [norm_mul, phase_norm, mul_one]
  exact hg _

lemma circleChirp_mass {g : ℝ → ℂ} {α : ℝ} (hα : α<1/2)
    (hs : tsupport g ⊆ Set.Icc (-α) α) (t : ℝ) :
    (∫ z : UnitAddCircle, ‖circleChirp g t z‖^2 ∂AddCircle.haarAddCircle) =
      ∫ x : ℝ, ‖g x‖^2 := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← AddCircle.integral_preimage 1 (-1/2)]
  calc
    _ = ∫ x in Set.Ioc (-1/2:ℝ) (-1/2+1), ‖g x‖^2 := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change ‖circleChirp g t (x : UnitAddCircle)‖^2 = ‖g x‖^2
      rw [circleChirp, AddCircle.liftIoc_coe_apply hx, norm_mul, phase_norm, mul_one]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : g x=0 := cutoff_zero hs (by
        intro ⟨hx1,hx2⟩
        apply hx
        constructor <;> linarith)
      simp [hz]

lemma circle_parseval (f : C(UnitAddCircle,ℂ)) :
    HasSum (fun w : ℤ ↦ ‖fourierCoeff f w‖^2)
      (∫ z : UnitAddCircle, ‖f z‖^2 ∂AddCircle.haarAddCircle) := by
  have hh := hasSum_sq_fourierCoeff (f.toLp 2 AddCircle.haarAddCircle ℂ)
  simp only [fourierCoeff_toLp] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle] with x hx
  rw [hx]

lemma coefficient_norm_le_one (f : C(UnitAddCircle,ℂ)) (hf : ∀ z, ‖f z‖≤1)
    (w : ℤ) : ‖fourierCoeff f w‖ ≤ 1 := by
  unfold fourierCoeff
  calc
    _ ≤ ∫ z : UnitAddCircle, ‖fourier (-w) z • f z‖ ∂AddCircle.haarAddCircle :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z : UnitAddCircle, (1:ℝ) ∂AddCircle.haarAddCircle := by
      apply integral_mono
      · exact (show Continuous (fun z ↦ ‖fourier (-w) z • f z‖) by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact integrable_const _
      · intro z
        simpa only [norm_smul, circle_fourier_norm, one_mul] using hf z
    _ = 1 := by simp

/-- Retained squared Fourier mass loses only O(1/T), uniformly in the
quadratic modulation. This is the scalar Parseval ingredient for spreading. -/
theorem row_mass_error {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1) {α : ℝ}
    (hα0 : 0≤α) (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α)
    {β : ℝ} (hβ : β ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, 1≤T →
      (∫ x : ℝ, ‖g x‖^2) - C/T ≤
        ∑ w ∈ box T β, ‖∫ x : ℝ, g x*phase (T*β) w x‖^2 := by
  obtain ⟨C,hC,hbound⟩ := offbox_weighted hg hgs hα0 hα hs hβ 1
  refine ⟨C*(∑' w, latticeWeight w),mul_nonneg hC (tsum_nonneg (fun w ↦ (latticeWeight_pos w).le)),?_⟩
  intro T hT
  let f : C(UnitAddCircle,ℂ) := ⟨circleChirp g (T*β),circleChirp_continuous hgs.continuous hα hs _⟩
  have hf (w : ℤ) : fourierCoeff f w = ∫ x : ℝ, g x*phase (T*β) w x :=
    circleChirp_coefficient hα hs _ _
  have hp := circle_parseval f
  change HasSum _ (∫ z : UnitAddCircle, ‖circleChirp g (T*β) z‖^2 ∂AddCircle.haarAddCircle) at hp
  rw [circleChirp_mass hα hs] at hp
  have he := hp.summable.sum_add_tsum_compl (s := box T β)
  rw [hp.tsum_eq] at he
  change (∑ w ∈ box T β, ‖fourierCoeff f w‖^2) +
    (∑' w : {w : ℤ // w ∉ box T β}, ‖fourierCoeff f w.val‖^2) = _ at he
  have ht : (∑' w : {w : ℤ // w ∉ box T β}, ‖fourierCoeff f w.val‖^2) ≤
      C/T*(∑' w, latticeWeight w) := by
    calc
      _ ≤ ∑' w : {w : ℤ // w ∉ box T β}, C/T*latticeWeight w.val := by
        apply (hp.summable.subtype _).tsum_le_tsum
        · intro w
          have hn := coefficient_norm_le_one f (circleChirp_norm hg1 _) w.val
          have hb := hbound T hT w.val w.property
          change ‖fourierCoeff f w.val‖^2 ≤ _
          rw [hf]
          have hn' := norm_nonneg (fourierCoeff f w.val)
          rw [hf] at hn hn'
          simpa only [pow_one] using (show ‖∫ x : ℝ, g x*phase (T*β) w.val x‖^2 ≤
            C/T^1*latticeWeight w.val by nlinarith only [hn,hn',hb])
        · exact (latticeWeight_summable.mul_left (C/T)).subtype _
      _ ≤ ∑' w : ℤ, C/T*latticeWeight w := by
        exact ((latticeWeight_summable.mul_left (C/T)).subtype _).tsum_le_tsum_of_inj
          Subtype.val Subtype.val_injective
          (fun w _ ↦ mul_nonneg (div_nonneg hC (by linarith)) (latticeWeight_pos w).le)
          (fun _ ↦ le_rfl) (latticeWeight_summable.mul_left (C/T))
      _ = _ := tsum_mul_left
  simp_rw [hf] at he ht
  have heq : C/T*(∑' w, latticeWeight w) = (C*(∑' w, latticeWeight w))/T := by ring
  rw [heq] at ht
  linarith

/-- Tensoring finitely many uniformly bounded approximations preserves a
uniform O(1/T) error; both target functions may depend on T. -/
lemma finite_product_error {I : Type uI} {Z : Type uZ} (S : Finset I)
    (f h : I → ℝ → Z → ℂ)
    (hh : ∀ i ∈ S, ∀ T z, ‖h i T z‖≤1)
    (hf : ∀ i ∈ S, ∃ C : ℝ, 0≤C ∧ ∀ T, 1≤T → ∀ z, ‖f i T z-h i T z‖≤C/T) :
    ∃ C : ℝ, 0≤C ∧ ∀ T, 1≤T → ∀ z,
      ‖(∏ i ∈ S, f i T z)-(∏ i ∈ S, h i T z)‖ ≤ C/T := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i S hi ih =>
      obtain ⟨C,hC,hc⟩ := hf i (Finset.mem_insert_self _ _)
      obtain ⟨D,hD,hd⟩ := ih
        (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      refine ⟨(1+C)*D+C,by positivity,?_⟩
      intro T hT z
      have hT0 : 0<T := by linarith
      have hn : ‖f i T z‖ ≤ 1+C := by
        have hb := norm_sub_norm_le (f i T z) (h i T z)
        have hc' := hc T hT z
        have hh' := hh i (Finset.mem_insert_self _ _) T z
        have hcT : C/T≤C := (div_le_self hC hT)
        linarith
      have hp : ‖∏ j ∈ S, h j T z‖≤1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg (h j T z)) (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj) T z)
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      calc
        _ = ‖f i T z*((∏ j ∈ S, f j T z)-(∏ j ∈ S, h j T z)) +
          (f i T z-h i T z)*(∏ j ∈ S, h j T z)‖ := by congr 1; ring
        _ ≤ ‖f i T z‖*‖(∏ j ∈ S, f j T z)-(∏ j ∈ S, h j T z)‖ +
          ‖f i T z-h i T z‖*‖∏ j ∈ S, h j T z‖ := by
            simpa only [norm_mul] using norm_add_le
              (f i T z*((∏ j ∈ S, f j T z)-(∏ j ∈ S, h j T z)))
              ((f i T z-h i T z)*(∏ j ∈ S, h j T z))
        _ ≤ (1+C)*(D/T)+(C/T)*1 := by
          apply add_le_add
          · exact mul_le_mul hn (hd T hT z) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (hc T hT z) hp (norm_nonneg _) (by positivity)
        _ = _ := by ring

end
end QuadraticTail
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## OAI.Analysis.Littlewood.Spreading -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uI uE uJ uK

namespace AsymptoticallyMinimalLittlewood
namespace Spreading
noncomputable section
open QuadraticTail MeasureTheory Filter Topology Complex
open scoped BigOperators ContDiff FourierTransform SchwartzMap

/-- The uniform stationary-phase bound in the squared, scale-invariant form
needed for every retained spread Fourier coefficient. -/
lemma quadratic_norm_scaled {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1)
    {β : ℝ} (hβ : β≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ T, 0<T → ∀ u : ℝ,
      T*|β| *‖∫ x : ℝ, g x*phase (T*β) u x‖^2 ≤ (1+C/T)^2 := by
  let C := Real.pi / |β| * (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ (hg.toSchwartzMap hgs) : 𝓢(ℝ,ℂ)) ξ‖)
  have hC : 0≤C := mul_nonneg (div_nonneg Real.pi_pos.le (abs_nonneg _))
    (integral_nonneg (fun ξ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  refine ⟨C,hC,?_⟩
  intro T hT u
  obtain ⟨E,hE,he⟩ := uniform_quadratic_integration g hg hgs hβ hT u
  change ‖E‖≤C/T at hE
  change (∫ x : ℝ, g x*phase (T*β) u x) = _ at he
  have hphase : ‖realPhase (2*Real.pi*(Real.sign β/8-u^2/(2*T*β)))‖ = 1 := by
    exact norm_realPhase _
  have hsqrt : 0<Real.sqrt (T*|β|) := Real.sqrt_pos.mpr (mul_pos hT (abs_pos.mpr hβ))
  have hn : ‖g (u/(T*β))+E‖≤1+C/T :=
    (norm_add_le _ _).trans (add_le_add (hg1 _) hE)
  have hnorm : ‖∫ x : ℝ, g x*phase (T*β) u x‖ =
      ‖g (u/(T*β))+E‖/Real.sqrt (T*|β|) := by
    rw [he,norm_mul,norm_div,hphase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsqrt]
    ring
  rw [hnorm,div_pow,Real.sq_sqrt (mul_pos hT (abs_pos.mpr hβ)).le]
  have hc : 0≤1+C/T := by positivity
  have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  calc
    _ = ‖g (u/(T*β))+E‖^2 := by field_simp
    _ ≤ _ := hn2

variable {I : Type uI} [Fintype I] [DecidableEq I]

def multiBox (B : ℝ) (β : I → ℝ) : Finset (I → ℤ) :=
  Fintype.piFinset (fun i ↦ box B (β i))

def determinant (β : I → ℝ) : ℝ := ∏ i, |β i|

omit [DecidableEq I] in
lemma determinant_pos {β : I → ℝ} (hβ : ∀ i, β i≠0) : 0<determinant β :=
  Finset.prod_pos (fun i _ ↦ abs_pos.mpr (hβ i))

lemma multiBox_card_bound {B : ℝ} (hB : 0<B) (β : I → ℝ) :
    ((multiBox B β).card : ℝ) ≤ B^(Fintype.card I) * ∏ i, (|β i|+1/B) := by
  rw [multiBox,Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ i, (B*|β i|+1) := Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _)
      (fun i _ ↦ box_card_le hB.le _)
    _ = ∏ i, B*(|β i|+1/B) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma multiBox_eventual_card {β : I → ℝ} (hβ : ∀ i, β i≠0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ B : ℝ in atTop, ((multiBox B β).card : ℝ) ≤
      (1+ε)*B^(Fintype.card I)*determinant β := by
  have hd := determinant_pos hβ
  have hi : Tendsto (fun B : ℝ ↦ 1/B) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hp : Tendsto (fun B : ℝ ↦ ∏ i, (|β i|+1/B)) atTop (𝓝 (determinant β)) := by
    simpa only [add_zero,determinant] using tendsto_finsetProd Finset.univ
      (fun i _ ↦ tendsto_const_nhds.add hi)
  have hg : ∀ᶠ B : ℝ in atTop, (∏ i, (|β i|+1/B)) ≤ (1+ε)*determinant β :=
    (hp.eventually (eventually_lt_nhds (by nlinarith : determinant β < (1+ε)*determinant β))).mono (fun _ h ↦ h.le)
  filter_upwards [hg,eventually_gt_atTop (0:ℝ)] with B hb hB
  calc
    _ ≤ B^(Fintype.card I)*(∏ i, (|β i|+1/B)) := multiBox_card_bound hB β
    _ ≤ B^(Fintype.card I)*((1+ε)*determinant β) := mul_le_mul_of_nonneg_left hb (pow_nonneg hB.le _)
    _ = _ := by ring

omit [DecidableEq I] in

lemma tensor_coefficient_eventual {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1) {β : I → ℝ}
    (hβ : ∀ i, β i≠0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ B : ℝ in atTop, ∀ u : I → ℤ,
      B^(Fintype.card I)*determinant β *
        ‖∏ i, (∫ x : ℝ, g x*phase (B*β i) (u i) x)‖^2 ≤ 1+ε := by
  choose C hC hc using (fun i ↦ quadratic_norm_scaled hg hgs hg1 (hβ i))
  have hi : Tendsto (fun B : ℝ ↦ 1/B) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hp : Tendsto (fun B : ℝ ↦ ∏ i, (1+C i/B)^2) atTop (𝓝 1) := by
    have h (i : I) : Tendsto (fun B : ℝ ↦ (1+C i/B)^2) atTop (𝓝 1) := by
      have hci : Tendsto (fun B : ℝ ↦ C i/B) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hci).pow 2
    simpa using tendsto_finsetProd Finset.univ (fun i _ ↦ h i)
  have hp' : ∀ᶠ B : ℝ in atTop, (∏ i, (1+C i/B)^2) ≤ 1+ε :=
    (hp.eventually (eventually_lt_nhds (by linarith : (1:ℝ) < 1+ε))).mono (fun _ h ↦ h.le)
  filter_upwards [hp',eventually_gt_atTop (0:ℝ)] with B hb hB
  intro u
  calc
    _ = ∏ i, (B*|β i| *‖∫ x : ℝ, g x*phase (B*β i) (u i) x‖^2) := by
      rw [norm_prod,← Finset.prod_pow]
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,determinant]
    _ ≤ ∏ i, (1+C i/B)^2 := Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (mul_nonneg hB.le (abs_nonneg _)) (sq_nonneg _))
      (fun i _ ↦ hc i B hB (u i))
    _ ≤ _ := hb

lemma row_mass_le {g : ℝ → ℂ} (hgs : Continuous g) {α : ℝ}
    (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α) (T β : ℝ) :
    (∑ w ∈ box T β, ‖∫ x : ℝ, g x*phase (T*β) w x‖^2) ≤
      ∫ x : ℝ, ‖g x‖^2 := by
  let f : C(UnitAddCircle,ℂ) := ⟨circleChirp g (T*β),circleChirp_continuous hgs hα hs _⟩
  have hp := circle_parseval f
  have hb := hp.summable.sum_le_tsum (box T β) (fun w _ ↦ sq_nonneg _)
  rw [hp.tsum_eq] at hb
  change (∑ w ∈ box T β, ‖fourierCoeff (circleChirp g (T*β)) w‖^2) ≤
    ∫ z : UnitAddCircle, ‖circleChirp g (T*β) z‖^2 ∂AddCircle.haarAddCircle at hb
  simpa only [circleChirp_coefficient hα hs,circleChirp_mass hα hs] using hb

lemma row_mass_tendsto {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1) {α : ℝ}
    (hα0 : 0≤α) (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α)
    {β : ℝ} (hβ : β≠0) :
    Tendsto (fun T : ℝ ↦ ∑ w ∈ box T β,
      ‖∫ x : ℝ, g x*phase (T*β) w x‖^2) atTop (𝓝 (∫ x : ℝ, ‖g x‖^2)) := by
  obtain ⟨C,hC,h⟩ := row_mass_error hg hgs hg1 hα0 hα hs hβ
  have hi : Tendsto (fun T : ℝ ↦ C/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hi) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using h T hT
  · exact Eventually.of_forall (fun T ↦ row_mass_le hgs.continuous hα hs T β)

lemma tensor_mass_tendsto {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1) {α : ℝ}
    (hα0 : 0≤α) (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α)
    {β : I → ℝ} (hβ : ∀ i, β i≠0) :
    Tendsto (fun B : ℝ ↦ ∑ u ∈ multiBox B β,
      ‖∏ i, (∫ x : ℝ, g x*phase (B*β i) (u i) x)‖^2)
      atTop (𝓝 ((∫ x : ℝ, ‖g x‖^2)^(Fintype.card I))) := by
  have he (B : ℝ) : (∑ u ∈ multiBox B β,
      ‖∏ i, (∫ x : ℝ, g x*phase (B*β i) (u i) x)‖^2) =
      ∏ i, (∑ w ∈ box B (β i), ‖∫ x : ℝ, g x*phase (B*β i) w x‖^2) := by
    simp only [norm_prod,← Finset.prod_pow,multiBox]
    exact (Finset.prod_univ_sum (fun i : I ↦ box B (β i))
      (fun (i : I) (w : ℤ) ↦ ‖∫ x : ℝ, g x*phase (B*β i) w x‖^2)).symm
  simp_rw [he]
  simpa using tendsto_finsetProd Finset.univ
    (fun i _ ↦ row_mass_tendsto hg hgs hg1 hα0 hα hs (hβ i))

omit [DecidableEq I] in
lemma tensor_uniform_error {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖≤1) {α : ℝ}
    (hα0 : 0≤α) (hα : α<1/2) (hs : tsupport g ⊆ Set.Icc (-α) α)
    {β : I → ℝ} (hβ : ∀ i, β i≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 1≤B → ∀ z : I → UnitAddCircle,
      ‖(∏ i, rowTrunc g B (β i) (z i))-
        (∏ i, circleChirp g (B*β i) (z i))‖ ≤ C/B := by
  apply finite_product_error (I := I) (Z := I → UnitAddCircle) Finset.univ
    (fun (i : I) (B : ℝ) (z : I → UnitAddCircle) ↦ rowTrunc g B (β i) (z i))
    (fun (i : I) (B : ℝ) (z : I → UnitAddCircle) ↦ circleChirp g (B*β i) (z i))
  · intro i _ B z
    exact circleChirp_norm hg1 _ _
  · intro i _
    obtain ⟨C,hC,h⟩ := rowTrunc_error hg hgs hα0 hα hs (hβ i)
    exact ⟨C,hC,fun B hB z ↦ h B hB (z i)⟩

end
end Spreading
end AsymptoticallyMinimalLittlewood

namespace AsymptoticallyMinimalLittlewood
namespace Auxiliary
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex

def rowForm {n : ℕ} (s : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, (s k : ℝ) • LinearMap.proj k

lemma rowForm_apply {n : ℕ} (s : Fin n → ℤ) (x : Fin n → ℝ) :
    rowForm s x = ∑ k, (s k : ℝ)*x k := by simp [rowForm]

lemma rowForm_injective {n : ℕ} : Function.Injective (@rowForm n) := by
  classical
  intro s t h
  ext k
  have hh := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ ↦ f (Pi.single k 1)) h
  simp [rowForm_apply, Pi.single_apply, mul_ite] at hh
  exact_mod_cast hh

lemma positive_rowForm_ne_zero {n : ℕ} {s : Fin n → ℤ} (hs : positive n s) :
    rowForm s ≠ 0 := by
  intro hz
  apply primitive_ne_zero (positive_primitive hs)
  apply rowForm_injective
  simpa [rowForm] using hz

lemma positive_rowForm_nonparallel {n : ℕ} {s t : Fin n → ℤ}
    (hs : positive n s) (ht : positive n t) (hne : s ≠ t) (c : ℝ) :
    rowForm s ≠ c • rowForm t := by
  classical
  intro he
  apply hne
  apply (positive_parallel_eq hs ht (c := c) ?_).1
  intro k
  have hh := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ ↦ f (Pi.single k 1)) he
  simpa [rowForm_apply, Pi.single_apply, mul_ite] using hh

end
end Auxiliary
end AsymptoticallyMinimalLittlewood

namespace AsymptoticallyMinimalLittlewood.Auxiliary
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

lemma mFourier_norm_apply {J : Type uJ} [Fintype J] (s : J → ℤ)
    (x : J → UnitAddCircle) : ‖mFourier s x‖=1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

lemma mFourier_add_point {J : Type uJ} [Fintype J] (s : J → ℤ)
    (x y : J → UnitAddCircle) : mFourier s (x+y)=mFourier s x*mFourier s y := by
  simp only [mFourier, ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,
    zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

lemma mFourier_real {J : Type uJ} [Fintype J] (s : J → ℤ) (x : J → ℝ) :
    mFourier s (fun j ↦ (x j : UnitAddCircle)) =
      Complex.exp (Complex.I*(2*Real.pi*(∑ j, (s j : ℝ)*x j) : ℝ)) := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,Complex.ofReal_ofNat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma phase_tensor_character {n : ℕ} {J : Type uJ} [Fintype J]
    (s : Fin n → ℤ) (b : J → Fin n → ℝ) (B : ℝ) (z : J → ℝ) :
    (∏ j, phase (B*rowForm s (b j)) 0 (z j)) =
      mFourier s (fun k ↦ ((B/2*∑ j, b j k*z j^2 : ℝ) : UnitAddCircle)) := by
  rw [mFourier_real]
  simp only [phase,sub_zero,zero_mul,← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_pow,rowForm_apply]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end AsymptoticallyMinimalLittlewood.Auxiliary

namespace AsymptoticallyMinimalLittlewood.Auxiliary
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

lemma tensor_trunc_expand {J : Type uJ} [Fintype J] [DecidableEq J]
    (g : ℝ → ℂ) (B : ℝ) (β : J → ℝ) (z : J → UnitAddCircle) :
    (∏ j, rowTrunc g B (β j) (z j)) =
      ∑ u∈multiBox B β, (∏ j, ∫ x : ℝ, g x*phase (B*β j) (u j) x)*mFourier u z := by
  classical
  simp only [rowTrunc,multiBox,mFourier,ContinuousMap.coe_mk,← Finset.prod_mul_distrib]
  exact Finset.prod_univ_sum _ _

lemma cutoff_power {D : ℕ} {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∃ α : ℝ, 0<α ∧ α<1/2 ∧ tsupport g ⊆ Set.Icc (-α) α) ∧
      (∀ x, 0≤g x ∧ g x≤1) ∧
      1-δ < (∫ x : ℝ, g x^2)^D := by
  have hD : (0:ℝ)<D+1 := by positivity
  let ε : ℝ := δ/(D+1)
  have hε : 0<ε := div_pos hδ hD
  have hε1 : ε<1 := by dsimp [ε]; rw [div_lt_one hD]; have : (0:ℝ)≤D := Nat.cast_nonneg _; linarith
  obtain ⟨g,hgs,hgc,hga,hg,hm⟩ := Cutoff.unit_cutoff hε
  refine ⟨g,hgs,hgc,hga,hg,?_⟩
  have hb := one_add_mul_le_pow (a := -ε) (by linarith : (-2:ℝ)≤-ε) D
  have hp : (1-ε)^D ≤ (∫ x : ℝ, g x^2)^D := pow_le_pow_left₀ (by linarith) hm.le _
  have hi : (D : ℝ)*ε<δ := by dsimp [ε]; rw [← mul_div_assoc, div_lt_iff₀ hD]; nlinarith
  have hh : 1-δ < 1+(D:ℝ)*(-ε) := by linarith
  exact hh.trans_le (hb.trans (by simpa only [sub_eq_add_neg] using hp))

end
end AsymptoticallyMinimalLittlewood.Auxiliary

namespace AsymptoticallyMinimalLittlewood.Auxiliary
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

lemma mFourier_sum_type {J : Type uJ} {K : Type uK} [Fintype J] [Fintype K]
    (s : J → ℤ) (u : K → ℤ) (x : J ⊕ K → UnitAddCircle) :
    mFourier (Sum.elim s u) x = mFourier s (x ∘ Sum.inl)*mFourier u (x ∘ Sum.inr) := by
  simp only [mFourier,ContinuousMap.coe_mk,Fintype.prod_sum_type,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply]

lemma spread_numeric_coefficient {δ τ P Δ ρ U V : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) (hτ : 0<τ) (hP : 0<P) (hρ : 0<ρ)
    (_hU : 0≤U) (hV : 0≤V)
    (hdet : (1-δ)*τ*U/ρ ≤ Δ) (hdisc : P*Δ*V≤(1+δ)^2) :
    U*V/(1+δ)^2 ≤ ((1+δ)^3/(1-δ))*(ρ/(τ*P*(1+δ)^3)) := by
  have hd0 : 0<1-δ := sub_pos.mpr hδ1
  have hd1 : 0<1+δ := by linarith
  have hd2 := mul_le_mul_of_nonneg_right hdet (mul_nonneg hP.le hV)
  have hd3 := mul_le_mul_of_nonneg_left hdisc hρ.le
  have he : ((1-δ)*τ*U/ρ)*(P*V)*ρ=(1-δ)*τ*P*(U*V) := by field_simp
  have hd4 := mul_le_mul_of_nonneg_right hd2 hρ.le
  rw [he] at hd4
  have hraw : (1-δ)*τ*P*(U*V)≤ρ*(1+δ)^2 := by nlinarith only [hd3,hd4]
  have hr : ((1+δ)^3/(1-δ))*(ρ/(τ*P*(1+δ)^3))=ρ/((1-δ)*τ*P) := by
    field_simp
  rw [hr]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd1) (by positivity)).mpr
  nlinarith only [hraw]

lemma spread_numeric_width {δ τ P Δ ρ U L : ℝ}
    (hδ : 0<δ) (hτ : 0<τ) (hP : 0<P) (hρ : 0<ρ)
    (hdet : Δ ≤ (1+δ)*τ*U/ρ) (hcard : L≤(1+δ)*P*Δ) :
    L*(ρ/(τ*P*(1+δ)^3))≤U/(1+δ) := by
  have hd1 : 0<1+δ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hdet (mul_nonneg hd1.le hP.le)
  have h2 := mul_le_mul_of_nonneg_right (hcard.trans h1) hρ.le
  have he : (1+δ)*P*((1+δ)*τ*U/ρ)*ρ=τ*P*(1+δ)^2*U := by field_simp
  rw [he] at h2
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hd1).mpr
  have hh := mul_le_mul_of_nonneg_right h2 hd1.le
  nlinarith only [hh]

lemma spread_numeric_energy {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1/20) :
    (1-3*δ)^2 ≤ ((1-δ)*(1-2*δ))/(1+δ)^2 := by
  have h1 : 0≤1-3*δ := by linarith
  have h2 : 0≤1-2*δ := by linarith
  have hd : 0<1+δ := by linarith
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  have hh : (1-3*δ)*(1+δ)≤1-2*δ := by nlinarith [sq_nonneg δ]
  have hsq : ((1-3*δ)*(1+δ))^2≤(1-2*δ)^2 := sq_le_sq₀ (mul_nonneg h1 hd.le) h2 |>.mpr hh
  nlinarith [mul_nonneg hδ.le h2]

end
end AsymptoticallyMinimalLittlewood.Auxiliary

end OAI

end

/-! ## OAI.Analysis.Littlewood.SamplingTail -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open MeasureTheory FourierTransform Filter Topology Complex
open scoped BigOperators FourierTransform SchwartzMap ContDiff
open QuadraticTail

def latticeWeight (w : ℤ) : ℝ := 1/(1+|(w:ℝ)|)^2

lemma latticeWeight_pos (w : ℤ) : 0 < latticeWeight w := by
  dsimp [latticeWeight]
  positivity

lemma latticeWeight_summable : Summable latticeWeight := by
  have hn : Summable (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h
  have hpos : (fun n : ℕ ↦ latticeWeight (n : ℤ)) = (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    funext n
    simp [latticeWeight]
  have hneg : (fun n : ℕ ↦ latticeWeight (-(n : ℤ))) = (fun n : ℕ ↦ 1/(1+(n:ℝ))^2) := by
    funext n
    simp [latticeWeight]
  exact Summable.of_nat_of_neg (hpos ▸ hn) (hneg ▸ hn)

def sampledChirp (g : ℝ → ℂ) (N β b : ℝ) (x : ℝ) : ℂ :=
  g (x/N)*phase (β/N) (-b) x

lemma sampledChirp_compact {g : ℝ → ℂ} (hg : HasCompactSupport g)
    {N : ℝ} (hN : N≠0) (β b : ℝ) : HasCompactSupport (sampledChirp g N β b) := by
  have h := hg.comp_homeomorph (Homeomorph.mulRight₀ N⁻¹ (inv_ne_zero hN))
  exact (show HasCompactSupport (fun x : ℝ ↦ g (x/N)) from by
    simpa only [Function.comp_def,Homeomorph.coe_mulRight₀,div_eq_mul_inv] using h).mul_right

lemma sampledChirp_smooth {g : ℝ → ℂ} (hgs : ContDiff ℝ ∞ g)
    (N β b : ℝ) : ContDiff ℝ ∞ (sampledChirp g N β b) := by
  exact (hgs.comp (by fun_prop)).mul (phase_smooth _ _)

lemma sampledChirp_fourier (g : ℝ → ℂ) {N : ℝ} (hN : 0<N) (β b u : ℝ) :
    𝓕 (sampledChirp g N β b) u =
      (N : ℂ)*(∫ x : ℝ, g x*phase (N*β) (N*(u-b)) x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun x : ℝ ↦ Complex.exp ((-2*Real.pi*x*u : ℝ)*Complex.I) • sampledChirp g N β b x)=
      (fun x : ℝ ↦ (g x*phase (N*β) (N*(u-b)) x)) ∘ (fun x : ℝ ↦ x/N) := by
    funext x
    dsimp only [sampledChirp,Function.comp_def,phase,smul_eq_mul]
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hN.ne', Complex.ofReal_ne_zero.mpr hN.ne']
    ring
  rw [he]
  change (∫ x : ℝ, (g (x*N⁻¹)*phase (N*β) (N*(u-b)) (x*N⁻¹))) = _
  rw [Measure.integral_comp_inv_mul_right
    (fun x : ℝ ↦ g x*phase (N*β) (N*(u-b)) x) N,abs_of_pos hN,Complex.real_smul]

lemma poisson_chirp {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    {N : ℝ} (hN : 0<N) (β b : ℝ) :
    (∑' k : ℤ, g ((k : ℝ)/N)*phase (β/N) (-b) k)=
      (N : ℂ)*∑' l : ℤ, ∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x := by
  let f := (sampledChirp_compact hg hN.ne' β b).toSchwartzMap (sampledChirp_smooth hgs N β b)
  have h := f.tsum_eq_tsum_fourier 0
  simp only [zero_add,AddCircle.coe_zero,fourier_eval_zero, mul_one] at h
  change (∑' k : ℤ, sampledChirp g N β b k)=_ at h
  change (∑' k : ℤ, sampledChirp g N β b k)=_
  rw [h,← tsum_mul_left]
  apply tsum_congr
  intro l
  change 𝓕 (sampledChirp g N β b) (l : ℝ)=_
  exact sampledChirp_fourier g hN β b l

lemma poisson_tail_bound {g : ℝ → ℂ} (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    {A B β L : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (hL : 2*(|β| * A+B)+1≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ N b : ℝ, 0<N → |b|≤B → ∀ l : ℤ,
      L≤|(l : ℝ)| →
      N^2*‖∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x‖≤C*latticeWeight l := by
  obtain ⟨C,hC,hbound⟩ := polynomial_decay 2 (1/4) |β| (by norm_num) (abs_nonneg β) g hg hgs 0
  refine ⟨C,hC,?_⟩
  intro N b hN hb l hl
  have hℓ : 2*(|β| * A+B)+1≤|(l : ℝ)| := hL.trans hl
  have hM : 0<N*(1+|(l : ℝ)|) := by positivity
  have ht : |N*β|≤|β| * (N*(1+|(l : ℝ)|)) := by
    rw [abs_mul,abs_of_pos hN]
    nlinarith [mul_nonneg (abs_nonneg β) (abs_nonneg (l : ℝ))]
  have hs : ∀ x∈tsupport g, 1/4*(N*(1+|(l : ℝ)|))≤|N*β*x-N*((l : ℝ)-b)| := by
    intro x hx
    have hxA : |x|≤A := abs_le.mpr (hsupp hx)
    have hβx : |β*x|≤|β| * A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxA (abs_nonneg β)
    have htri : |(l : ℝ)|≤|β*x-((l : ℝ)-b)|+|β*x|+|b| := by
      have h := abs_add_le ((l : ℝ)-b-β*x) (β*x+b)
      have h' := abs_add_le (β*x) b
      rw [show (l : ℝ)-b-β*x+(β*x+b)=l by ring, abs_sub_comm ((l : ℝ)-b) (β*x)] at h
      linarith
    have hlo : (1+|(l : ℝ)|)/4≤|β*x-((l : ℝ)-b)| := by
      nlinarith [mul_nonneg (abs_nonneg β) hA]
    have he : N*β*x-N*((l : ℝ)-b)=N*(β*x-((l : ℝ)-b)) := by ring
    rw [he,abs_mul,abs_of_pos hN]
    nlinarith [mul_le_mul_of_nonneg_left hlo hN.le]
  have h := hbound (N*β) (N*((l : ℝ)-b)) (N*(1+|(l : ℝ)|)) hM ht hs
  simp only [Nat.zero_add,osc,amp,pow_zero,div_one] at h
  dsimp [latticeWeight]
  rw [mul_one_div,le_div_iff₀ (by positivity : (0 : ℝ)<(1+|(l : ℝ)|)^2)]
  nlinarith only [h]

def stationaryWave (g : ℝ → ℂ) (N β b : ℝ) (l : ℤ) : ℂ :=
  (realPhase (2*Real.pi*(Real.sign β/8-N*((l : ℝ)-b)^2/(2*β))) /
    (Real.sqrt |β| : ℂ))*g (((l : ℝ)-b)/β)

lemma stationaryWave_norm (g : ℝ → ℂ) (N β b : ℝ) (l : ℤ) :
    ‖stationaryWave g N β b l‖=‖g (((l : ℝ)-b)/β)‖/Real.sqrt |β| := by
  rw [stationaryWave,norm_mul,norm_div,norm_realPhase,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma normalized_integral_error {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {β : ℝ} (hβ : β≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ N b : ℝ, 0<N → ∀ l : ℤ,
      ‖(Real.sqrt N : ℂ)*(∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x)-
        stationaryWave g N β b l‖ ≤ C/N := by
  let C₀ := Real.pi/|β| *(∫ ξ : ℝ, ξ^2*‖(𝓕⁻ (hg.toSchwartzMap hgs) : 𝓢(ℝ,ℂ)) ξ‖)
  have hC0 : 0≤C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀/Real.sqrt |β|,by positivity,?_⟩
  intro N b hN l
  obtain ⟨E,hE,hEq⟩ := uniform_quadratic_integration g hg hgs hβ hN (N*((l : ℝ)-b))
  have hsN : (Real.sqrt N : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  have hsβ : (Real.sqrt |β| : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hβ)).ne'
  have hephase : (N*((l : ℝ)-b))^2/(2*N*β)=N*((l : ℝ)-b)^2/(2*β) := by field_simp
  have hestat : N*((l : ℝ)-b)/(N*β)=((l : ℝ)-b)/β := by field_simp
  have hint : (∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x)=
      (realPhase (2*Real.pi*(Real.sign β/8-N*((l : ℝ)-b)^2/(2*β)))/
        ((Real.sqrt N : ℂ)*(Real.sqrt |β| : ℂ)))*(g (((l : ℝ)-b)/β)+E) := by
    simpa only [phase,realPhase,hephase,hestat,Real.sqrt_mul hN.le,Complex.ofReal_mul] using hEq
  rw [hint]
  have he : (Real.sqrt N : ℂ)*
      ((realPhase (2*Real.pi*(Real.sign β/8-N*((l : ℝ)-b)^2/(2*β)))/
        ((Real.sqrt N : ℂ)*(Real.sqrt |β| : ℂ)))*(g (((l : ℝ)-b)/β)+E))-
        stationaryWave g N β b l =
      realPhase (2*Real.pi*(Real.sign β/8-N*((l : ℝ)-b)^2/(2*β)))/
        (Real.sqrt |β| : ℂ)*E := by unfold stationaryWave; field_simp ; ring
  rw [he,norm_mul,norm_div,norm_realPhase,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 1/Real.sqrt |β| *(C₀/N) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (C₀/Real.sqrt |β|)/N := by ring

lemma stationaryWave_zero {g : ℝ → ℂ} {A B β L : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (hβ : β≠0) (hL : 2*(|β| *A+B)+1≤L)
    {b : ℝ} (hb : |b|≤B) {l : ℤ} (hl : L≤|(l : ℝ)|) (N : ℝ) :
    stationaryWave g N β b l=0 := by
  have hβ0 := abs_pos.mpr hβ
  have hg : g (((l : ℝ)-b)/β)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hx := abs_le.mpr (hsupp hm)
    rw [abs_div] at hx
    have hx' := (div_le_iff₀ hβ0).mp hx
    have ht : |(l : ℝ)|≤|(l : ℝ)-b|+|b| := by simpa using abs_add_le ((l : ℝ)-b) b
    nlinarith [mul_nonneg (abs_nonneg β) hA]
  simp [stationaryWave,hg]

lemma int_abs_large_of_not_mem {R : ℕ} {l : ℤ}
    (hl : l∉Finset.Icc (-(R : ℤ)) R) : (R : ℝ)≤|(l : ℝ)| := by
  simp only [Finset.mem_Icc,not_and_or] at hl
  rcases hl with hl | hl
  · have hh : (l : ℝ) < -(R : ℝ) := by exact_mod_cast (lt_of_not_ge hl)
    have hab := neg_le_abs (l : ℝ)
    linarith
  · have hh : (R : ℝ)<l := by exact_mod_cast (lt_of_not_ge hl)
    exact hh.le.trans (le_abs_self _)

/-- The exact fixed-data sampling estimate, centered at zero; a nonzero center
is obtained by shifting the linear frequency and a unit scalar phase. -/
theorem uniform_poisson_chirp {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {A B β : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (hβ : β≠0) :
    ∃ J : Finset ℤ, ∃ C : ℝ, 0≤C ∧ ∀ N b : ℝ, 1≤N → |b|≤B →
      (∀ l∉J, stationaryWave g N β b l=0) ∧
      ‖(1/(Real.sqrt N : ℂ))*(∑' k : ℤ, g ((k : ℝ)/N)*phase (β/N) (-b) k)-
        ∑ l∈J, stationaryWave g N β b l‖≤C/N := by
  classical
  obtain ⟨R,hR⟩ := exists_nat_gt (2*(|β| * A+B)+1)
  let J : Finset ℤ := Finset.Icc (-(R : ℤ)) R
  obtain ⟨C₀,hC₀,herr⟩ := normalized_integral_error hg hgs hβ
  obtain ⟨C₁,hC₁,htail⟩ := poisson_tail_bound hg hgs hA hB hsupp hR.le
  let w : ℤ → ℝ := fun l ↦ (if l∈J then C₀ else 0)+C₁*latticeWeight l
  have hw0 (l : ℤ) : 0≤w l := add_nonneg (by split_ifs <;> positivity) (mul_nonneg hC₁ (latticeWeight_pos l).le)
  have hw : Summable w := by
    apply Summable.add
    · exact summable_of_ne_finset_zero (s := J) (by intro l hl; simp [hl])
    · exact latticeWeight_summable.mul_left C₁
  refine ⟨J,∑' l, w l,tsum_nonneg hw0,?_⟩
  intro N b hN hb
  have hN0 : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hsN0 : 0<Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN : Real.sqrt N≤N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hzero (l : ℤ) (hl : l∉J) : stationaryWave g N β b l=0 :=
    stationaryWave_zero hA hB hsupp hβ hR.le hb (int_abs_large_of_not_mem hl) N
  refine ⟨hzero,?_⟩
  let I (l : ℤ) : ℂ := (Real.sqrt N : ℂ)*(∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x)
  let W := stationaryWave g N β b
  have hW : Summable W := summable_of_ne_finset_zero (s := J) hzero
  have heBound (l : ℤ) : ‖I l-W l‖≤w l/N := by
    by_cases hl : l∈J
    · have h := herr N b hN0 l
      have hw' : C₀≤w l := by dsimp [w]; rw [ite_eq_left hl]; exact le_add_of_nonneg_right (mul_nonneg hC₁ (latticeWeight_pos l).le)
      exact h.trans (div_le_div_of_nonneg_right hw' hN0.le)
    · have ht := htail N b hN0 hb l (int_abs_large_of_not_mem hl)
      have heq : ‖I l-W l‖=Real.sqrt N*‖∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x‖ := by
        dsimp [I,W]; rw [hzero l hl,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsN0]
      rw [heq]
      dsimp [w]
      rw [ite_eq_right hl,zero_add,le_div_iff₀ hN0]
      have hnorm := norm_nonneg (∫ x : ℝ, g x*phase (N*β) (N*((l : ℝ)-b)) x)
      nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hsN) hnorm,mul_nonneg hN0.le (mul_nonneg (sub_nonneg.mpr hsN) hnorm)]
  have he : Summable (fun l ↦ I l-W l) :=
    (hw.div_const N).of_norm_bounded heBound
  have hI : Summable I := by
    convert he.add hW using 1
    funext l
    ring
  have hsum := norm_tsum_le_tsum_norm he.norm
  have hnorm : ‖∑' l, (I l-W l)‖≤(∑' l, w l)/N := by
    apply hsum.trans
    rw [← tsum_div_const]
    exact Summable.tsum_le_tsum heBound he.norm (hw.div_const N)
  rw [hI.tsum_sub hW] at hnorm
  have hWsum : (∑' l, W l)=∑ l∈J, W l := tsum_eq_sum hzero
  rw [hWsum] at hnorm
  have hIsum : (∑' l, I l)=(1/(Real.sqrt N : ℂ))*
      (∑' k : ℤ, g ((k : ℝ)/N)*phase (β/N) (-b) k) := by
    rw [poisson_chirp hg hgs hN0 β b]
    change (∑' l, (Real.sqrt N : ℂ)*_) = _
    rw [tsum_mul_left]
    have hsq : (Real.sqrt N : ℂ)^2=(N : ℂ) := by exact_mod_cast Real.sq_sqrt hN0.le
    have hfac : (1/(Real.sqrt N : ℂ))*(N : ℂ)=(Real.sqrt N : ℂ) := by
      rw [← hsq]
      field_simp [Complex.ofReal_ne_zero.mpr hsN0.ne']
    rw [← mul_assoc,hfac]
  simpa only [hIsum,W] using hnorm

end
end AsymptoticallyMinimalLittlewood.Sampling

end OAI

end

/-! ## OAI.Analysis.Littlewood.SamplingEnergy -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail

/-- The off-diagonal average with nonzero curvature, used in the sampled
energy calculation. The amplitude bound is later applied to the squared cutoff. -/
theorem curved_average_zero {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {A D β : ℝ} (hA : 0≤A) (hD : 0≤D)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (hbound : ∀ x, ‖g x‖≤D)
    (hβ : β≠0) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ ‖(1/(N : ℂ))*(∑' k : ℤ,
      g ((k : ℝ)/N)*phase (β/N) (-b) k)‖) atTop (𝓝 0) := by
  obtain ⟨J,C,hC,herr⟩ := uniform_poisson_chirp hg hgs hA (abs_nonneg b) hsupp hβ
  let R := (J.card : ℝ)*D/Real.sqrt |β|+C
  have hR : 0≤R := by dsimp [R]; positivity
  have ht : Tendsto (fun N : ℕ ↦ R/Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop R
  apply squeeze_zero' (Eventually.of_forall (fun N ↦ norm_nonneg _)) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : 1≤(N : ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N : ℝ) := by positivity
  have hsN : 0<Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have he := (herr N b hNr le_rfl).2
  let S : ℂ := ∑' k : ℤ, g ((k : ℝ)/N)*phase (β/N) (-b) k
  have hw : ‖∑ l∈J, stationaryWave g N β b l‖≤(J.card : ℝ)*D/Real.sqrt |β| := by
    calc
      _ ≤ ∑ l∈J, ‖stationaryWave g N β b l‖ := norm_sum_le _ _
      _ ≤ ∑ _l∈J, D/Real.sqrt |β| := Finset.sum_le_sum (fun l _ ↦ by
        rw [stationaryWave_norm]; exact div_le_div_of_nonneg_right (hbound _) (Real.sqrt_nonneg _))
      _ = _ := by simp; ring
  have he' : ‖(1/(Real.sqrt (N : ℝ) : ℂ))*S‖≤R := by
    have hh := norm_add_le ((1/(Real.sqrt (N : ℝ) : ℂ))*S-∑ l∈J, stationaryWave g N β b l)
      (∑ l∈J, stationaryWave g N β b l)
    rw [sub_add_cancel] at hh
    have hdiv : C/(N : ℝ)≤C := (div_le_iff₀ hN0).mpr (by nlinarith)
    dsimp [R]
    linarith
  have heq : ‖(1/(N : ℂ))*S‖=‖(1/(Real.sqrt (N : ℝ) : ℂ))*S‖/Real.sqrt (N : ℝ) := by
    simp only [norm_mul,norm_div,norm_one,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hsN]
    have hsq := Real.sq_sqrt hN0.le
    field_simp
    rw [hsq]
    ring
  change ‖(1/(N : ℂ))*S‖≤_
  rw [heq]
  exact div_le_div_of_nonneg_right he' hsN.le

/-- The linear (equal-curvature) case of the same off-diagonal calculation. -/
theorem linear_integral_decay {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {b : ℝ} {l : ℤ} (hl : (l : ℝ)≠b) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℝ, 0<N →
      N^2*‖∫ x : ℝ, g x*phase 0 (N*((l : ℝ)-b)) x‖≤C := by
  obtain ⟨C,hC,h⟩ := polynomial_decay 2 |(l : ℝ)-b| 0
    (abs_pos.mpr (sub_ne_zero.mpr hl)) le_rfl g hg hgs 0
  refine ⟨C,hC,?_⟩
  intro N hN
  have he := h 0 (N*((l : ℝ)-b)) N hN (by simp) (by
    intro x hx
    simp only [zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hN]
    exact le_of_eq (mul_comm _ _))
  simpa only [Nat.zero_add,osc,amp,pow_zero,div_one] using he

/-- Averaged Poisson summation after removing a finite resonant set. This
single estimate handles both the diagonal Riemann sum and equal-curvature
cross terms without any uniformity in the packing data. -/
theorem linear_average_error {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {A : ℝ} (hA : 0≤A)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (b : ℝ) (S : Finset ℤ)
    (hres : ∀ l∉S, (l : ℝ)≠b) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℝ, 0<N →
      ‖(1/(N : ℂ))*(∑' k : ℤ, g ((k : ℝ)/N)*phase 0 (-b) k)-
        ∑ l∈S, ∫ x : ℝ, g x*phase 0 (N*((l : ℝ)-b)) x‖≤C/N^2 := by
  classical
  obtain ⟨R,hR⟩ := exists_nat_gt (2*|b|+1)
  let J : Finset ℤ := Finset.Icc (-(R : ℤ)) R
  obtain ⟨C₀,hC₀,ht⟩ := poisson_tail_bound hg hgs (β := 0) hA (abs_nonneg b) hsupp
    (by simpa using hR.le)
  have hex (l : ℤ) : ∃ C : ℝ, 0≤C ∧ ∀ N : ℝ, 0<N → l∉S →
      N^2*‖∫ x : ℝ, g x*phase 0 (N*((l : ℝ)-b)) x‖≤C := by
    by_cases hl : l∈S
    · exact ⟨0,le_rfl,fun _ _ hn ↦ False.elim (hn hl)⟩
    · obtain ⟨C,hC,h⟩ := linear_integral_decay hg hgs (hres l hl)
      exact ⟨C,hC,fun N hN _ ↦ h N hN⟩
  choose c hc hdec using hex
  let w (l : ℤ) : ℝ := (if l∈J then c l else 0)+C₀*latticeWeight l
  have hw0 (l : ℤ) : 0≤w l := by
    dsimp [w]
    exact add_nonneg (by split_ifs; exact hc l; exact le_rfl)
      (mul_nonneg hC₀ (latticeWeight_pos l).le)
  have hw : Summable w := (summable_of_ne_finset_zero (s := J) (by
    intro l hl; simp [hl])).add (latticeWeight_summable.mul_left C₀)
  refine ⟨∑' l, w l,tsum_nonneg hw0,?_⟩
  intro N hN
  let I (l : ℤ) : ℂ := ∫ x : ℝ, g x*phase 0 (N*((l : ℝ)-b)) x
  let E (l : ℤ) : ℂ := if l∈S then 0 else I l
  have he (l : ℤ) : ‖E l‖≤w l/N^2 := by
    by_cases hs : l∈S
    · simp only [E,ite_eq_left hs,norm_zero]; exact div_nonneg (hw0 l) (sq_nonneg N)
    · simp only [E,ite_eq_right hs]
      rw [le_div_iff₀ (sq_pos_of_pos hN)]
      rw [mul_comm]
      by_cases hl : l∈J
      · exact (hdec l N hN hs).trans (by dsimp [w]; rw [ite_eq_left hl]; exact le_add_of_nonneg_right (mul_nonneg hC₀ (latticeWeight_pos l).le))
      · have hh := ht N b hN le_rfl l (int_abs_large_of_not_mem hl)
        simpa only [mul_zero,w,ite_eq_right hl,zero_add,I] using hh
  have hE : Summable E := (hw.div_const (N^2)).of_norm_bounded he
  have hIS : Summable (fun l ↦ if l∈S then I l else 0) :=
    summable_of_ne_finset_zero (s := S) (by intro l hl; simp [hl])
  have hI : Summable I := by
    convert hE.add hIS using 1
    funext l
    dsimp [E]
    split_ifs <;> simp
  have hsum : (∑' l, I l)-(∑ l∈S, I l)=∑' l, E l := by
    have ht : (∑' l, if l∈S then I l else 0)=∑ l∈S, I l := by
      rw [tsum_eq_sum (s := S) (by intro l hl; simp [hl])]
      exact Finset.sum_congr rfl (fun l hl ↦ ite_eq_left hl)
    rw [← ht]
    rw [← hI.tsum_sub hIS]
    apply tsum_congr
    intro l
    dsimp [E]; split_ifs <;> simp
  rw [show (∑' k : ℤ, g ((k : ℝ)/N)*phase 0 (-b) k)=
      (N : ℂ)*∑' l, I l by simpa only [mul_zero,zero_div,I] using poisson_chirp hg hgs hN 0 b]
  rw [← mul_assoc,one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hN.ne'),one_mul,hsum]
  apply (norm_tsum_le_tsum_norm hE.norm).trans
  rw [← tsum_div_const]
  exact Summable.tsum_le_tsum he hE.norm (hw.div_const (N^2))

lemma linear_average_zero {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {A : ℝ} (hA : 0≤A)
    (hsupp : tsupport g⊆Set.Icc (-A) A) (b : ℝ)
    (hb : ∀ l : ℤ, (l : ℝ)≠b) :
    Tendsto (fun N : ℕ ↦ ‖(1/(N : ℂ))*(∑' k : ℤ,
      g ((k : ℝ)/N)*phase 0 (-b) k)‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := linear_average_error hg hgs hA hsupp b ∅ (fun l _ ↦ hb l)
  apply squeeze_zero' (Eventually.of_forall (fun N ↦ norm_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : 1≤(N : ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N : ℝ) := by positivity
  have hh := h N hN0
  simp only [Finset.sum_empty,sub_zero] at hh
  apply hh.trans
  exact div_le_div_of_nonneg_left hC hN0 (by nlinarith)

lemma phase_zero (x : ℝ) : phase 0 0 x=1 := by simp [phase]

lemma unphased_average {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) {A : ℝ} (hA : 0≤A)
    (hsupp : tsupport g⊆Set.Icc (-A) A) :
    Tendsto (fun N : ℕ ↦ (1/(N : ℂ))*(∑' k : ℤ, g ((k : ℝ)/N)))
      atTop (𝓝 (∫ x : ℝ, g x)) := by
  obtain ⟨C,hC,h⟩ := linear_average_error hg hgs hA hsupp 0 {0} (by
    intro l hl
    exact_mod_cast (show l≠0 by simpa only [Finset.mem_singleton] using hl))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun N ↦ norm_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : 1≤(N : ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N : ℝ) := by positivity
  have hh := h N hN0
  simp only [neg_zero,phase_zero,mul_one,Finset.sum_singleton,Int.cast_zero,
    sub_zero,mul_zero] at hh
  exact hh.trans (div_le_div_of_nonneg_left hC hN0 (by nlinarith))

lemma tsum_eq_sum_fin {N : ℕ} (f : ℤ → ℂ)
    (hf : ∀ k : ℤ, k<0 ∨ (N : ℤ)≤k → f k=0) :
    (∑' k : ℤ, f k)=∑ k : Fin N, f k.val := by
  classical
  let s : Finset ℤ := Finset.univ.image (fun k : Fin N ↦ (k.val : ℤ))
  have hz (k : ℤ) (hk : k∉s) : f k=0 := by
    apply hf
    by_contra he
    push Not at he
    apply hk
    have hknat : k.toNat<N := by omega
    exact Finset.mem_image.mpr ⟨⟨k.toNat,hknat⟩,Finset.mem_univ _,by
      change (k.toNat : ℤ)=k
      exact Int.toNat_of_nonneg (by omega)⟩
  rw [tsum_eq_sum hz]
  exact Finset.sum_image (by
    intro i _ j _ he
    apply Fin.ext
    change (i.val : ℤ)=(j.val : ℤ) at he
    exact_mod_cast he)

lemma sampled_support_zero {g : ℝ → ℂ} (hg : tsupport g⊆Set.Ioo (0:ℝ) 1)
    {N : ℕ} (hN : 0<N) {k : ℤ} (hk : k<0 ∨ (N : ℤ)≤k) :
    g ((k : ℝ)/N)=0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hh := hg hx
  have hNr : 0<(N : ℝ) := by exact_mod_cast hN
  rcases hk with hk | hk
  · have hkr : (k : ℝ)<0 := by exact_mod_cast hk
    have : (k : ℝ)/N<0 := div_neg_of_neg_of_pos hkr hNr
    linarith [hh.1]
  · have hkr : (N : ℝ)≤k := by exact_mod_cast hk
    have : 1≤(k : ℝ)/N := (le_div_iff₀ hNr).mpr (by simpa using hkr)
    linarith [hh.2]

def finiteAverage (g : ℝ → ℂ) (N : ℕ) (β b : ℝ) : ℂ :=
  (1/(N : ℂ))*∑ k : Fin N, g ((k : ℝ)/N)*phase (β/N) (-b) k

lemma finiteAverage_eq {g : ℝ → ℂ} (hg : tsupport g⊆Set.Ioo (0:ℝ) 1)
    {N : ℕ} (hN : 0<N) (β b : ℝ) :
    finiteAverage g N β b=(1/(N : ℂ))*(∑' k : ℤ, g ((k : ℝ)/N)*phase (β/N) (-b) k) := by
  rw [tsum_eq_sum_fin _ (fun k hk ↦ by rw [sampled_support_zero hg hN hk,zero_mul])]
  rfl

lemma finiteAverage_zero {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hsupp : tsupport g⊆Set.Ioo (0:ℝ) 1)
    {D β b : ℝ} (hD : 0≤D) (hbound : ∀ x, ‖g x‖≤D)
    (hfreq : β≠0 ∨ ∀ l : ℤ, (l : ℝ)≠b) :
    Tendsto (fun N : ℕ ↦ ‖finiteAverage g N β b‖) atTop (𝓝 0) := by
  have hs : tsupport g⊆Set.Icc (-1:ℝ) 1 := fun x hx ↦
    ⟨by linarith [(hsupp hx).1],(hsupp hx).2.le⟩
  have ht : Tendsto (fun N : ℕ ↦ ‖(1/(N : ℂ))*(∑' k : ℤ,
      g ((k : ℝ)/N)*phase (β/N) (-b) k)‖) atTop (𝓝 0) := by
    by_cases hβ : β=0
    · rw [hβ]
      simpa only [zero_div] using linear_average_zero hg hgs (by norm_num : (0:ℝ)≤1) hs b
        (hfreq.resolve_left (not_not.mpr hβ))
    · exact curved_average_zero hg hgs (by norm_num : (0:ℝ)≤1) hD hs hbound hβ b
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [finiteAverage_eq hsupp (by omega)]

lemma finiteAverage_diagonal {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) (hsupp : tsupport g⊆Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N : ℕ ↦ finiteAverage g N 0 0) atTop (𝓝 (∫ x : ℝ, g x)) := by
  have hs : tsupport g⊆Set.Icc (-1:ℝ) 1 := fun x hx ↦
    ⟨by linarith [(hsupp hx).1],(hsupp hx).2.le⟩
  apply (unphased_average hg hgs (by norm_num : (0:ℝ)≤1) hs).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [finiteAverage_eq hsupp (by omega)]
  simp only [zero_div,neg_zero,phase_zero,mul_one]

lemma phase_mul (t u s v x : ℝ) : phase t u x*phase s v x=phase (t+s) (u+v) x := by
  rw [phase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_conj (t u x : ℝ) : conj (phase t u x)=phase (-t) (-u) x := by
  rw [phase,phase,← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

lemma phase_mul_conj (t u s v x : ℝ) :
    phase t u x*conj (phase s v x)=phase (t-s) (u-v) x := by
  rw [phase_conj,phase_mul]
  rfl

end
end AsymptoticallyMinimalLittlewood.Sampling

end OAI

end

/-! ## OAI.Analysis.Littlewood.ModeSampling -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uP

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail

lemma realPhase_mul_conj (x y : ℝ) :
    realPhase x*conj (realPhase y)=realPhase (x-y) := by
  rw [realPhase,realPhase,realPhase,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

lemma realPhase_zero : realPhase 0=1 := by simp [realPhase]

def modeSum {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (k : Fin N) : ℂ :=
  ∑ i, c i*realPhase (2*Real.pi*N*d i)*g i ((k : ℝ)/N)*phase (lam i/N) (-b i) k

lemma norm_sq_modeSum {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) :
    (((∑ k : Fin N, ‖modeSum g c lam b d N k‖^2)/(N : ℝ) : ℝ) : ℂ)=
      ∑ i, ∑ j, (c i*conj (c j))*realPhase (2*Real.pi*N*(d i-d j))*
        finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j) := by
  classical
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow]
  have he (z : ℂ) : (‖z‖ : ℂ)^2=z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp_rw [he]
  simp only [modeSum,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
  simp only [Finset.sum_div,finiteAverage,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul,Complex.ofReal_natCast]
  have hp := phase_mul_conj (lam i/N) (-b i) (lam j/N) (-b j) (k : ℝ)
  rw [← sub_div,show -b i - -b j= -(b i-b j) by ring] at hp
  have hd := realPhase_mul_conj (2*Real.pi*N*d i) (2*Real.pi*N*d j)
  rw [show 2*Real.pi*N*d i-2*Real.pi*N*d j=2*Real.pi*N*(d i-d j) by ring] at hd
  calc
    _ = (c i*conj (c j))*(realPhase (2*Real.pi*N*d i)*conj (realPhase (2*Real.pi*N*d j)))*
      (g i ((k : ℝ)/N)*conj (g j ((k : ℝ)/N)))*
      (phase (lam i/N) (-b i) k*conj (phase (lam j/N) (-b j) k))/(N : ℂ) := by ring
    _ = _ := by rw [hd,hp]; ring

lemma amplitude_pair_compact {g h : ℝ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ g x*conj (h x)) := hg.mul_right

lemma amplitude_pair_smooth {g h : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (fun x ↦ g x*conj (h x)) :=
  hg.mul (Complex.conjCLE.contDiff.comp hh)

lemma amplitude_pair_support {g h : ℝ → ℂ} (hg : tsupport g⊆Set.Ioo (0:ℝ) 1) :
    tsupport (fun x ↦ g x*conj (h x))⊆Set.Ioo (0:ℝ) 1 :=
  tsupport_mul_subset_left.trans hg

lemma diagonal_integral (g : ℝ → ℂ) :
    (∫ x : ℝ, g x*conj (g x))=((∫ x : ℝ, ‖g x‖^2 : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact integral_ofReal

/-- Fixed-data mean square sampling, including the equal-curvature case.
Separated blocks may be handled by the zero-product alternative. -/
theorem mode_energy {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1)
    (hfreq : ∀ i j, i≠j → (lam i≠lam j ∨ ∀ l : ℤ, (l : ℝ)≠b i-b j) ∨
      ∀ x, g i x*conj (g j x)=0) :
    Tendsto (fun N : ℕ ↦ (∑ k : Fin N, ‖modeSum g c lam b d N k‖^2)/(N : ℝ))
      atTop (𝓝 (∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2))) := by
  classical
  let V (i j : P) (N : ℕ) : ℂ := (c i*conj (c j))*realPhase (2*Real.pi*N*(d i-d j))*
    finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j)
  have hV (i j : P) : Tendsto (V i j) atTop
      (𝓝 (if i=j then ((‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2) : ℝ) : ℂ) else 0)) := by
    by_cases hij : i=j
    · subst j
      simp only [V,sub_self,mul_zero,realPhase_zero,mul_one]
      have h := (finiteAverage_diagonal (amplitude_pair_compact (hgc i))
        (amplitude_pair_smooth (hgs i) (hgs i)) (amplitude_pair_support (hgi i))).const_mul (c i*conj (c i))
      rw [diagonal_integral] at h
      simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul,ite_true] using h
    · rw [ite_eq_right hij]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have ht : Tendsto (fun N : ℕ ↦ ‖finiteAverage (fun x ↦ g i x*conj (g j x)) N
          (lam i-lam j) (b i-b j)‖) atTop (𝓝 0) := by
        rcases hfreq i j hij with hf | hz
        · apply finiteAverage_zero (amplitude_pair_compact (hgc i))
            (amplitude_pair_smooth (hgs i) (hgs j)) (amplitude_pair_support (hgi i))
            (by norm_num : (0:ℝ)≤1) ?_ (hf.imp (sub_ne_zero.mpr) id)
          intro x
          rw [norm_mul,norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hgb i x)).trans (hgb j x)
        · simp only [finiteAverage,hz,zero_mul,Finset.sum_const_zero,mul_zero,norm_zero]
          exact tendsto_const_nhds
      have he (N : ℕ) : ‖V i j N‖=‖c i*conj (c j)‖*
          ‖finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j)‖ := by
        simp only [V,norm_mul,norm_realPhase,mul_one]
      simp_rw [he]
      simpa only [mul_zero] using ht.const_mul ‖c i*conj (c j)‖
  have ht := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦ hV i j))
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  have ht' := continuous_re.tendsto _ |>.comp ht
  simp only [Complex.re_sum,Complex.ofReal_re] at ht'
  apply ht'.congr'
  filter_upwards [] with N
  have he := norm_sq_modeSum g c lam b d N
  dsimp [V] at *
  rw [← he]
  simp only [Complex.ofReal_re]

end
end AsymptoticallyMinimalLittlewood.Sampling

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail

lemma norm_sum_sparse {P : Type uP} (s : Finset P) (f : P → ℂ) {K : ℝ}
    (hK : 0≤K) (hb : ∀ i∈s, ‖f i‖≤K)
    (hs : ∀ i∈s, ∀ j∈s, f i≠0 → f j≠0 → i=j) : ‖∑ i∈s, f i‖≤K := by
  classical
  by_cases h : ∃ i∈s, f i≠0
  · obtain ⟨i,hi,hfi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hb i hi
    · intro j hj hji
      by_contra hjf
      exact hji (hs j hj i hi hjf hfi)
    · exact fun hn ↦ (hn hi).elim
  · have hz : ∀ i∈s, f i=0 := by simpa using h
    simpa only [Finset.sum_eq_zero hz,norm_zero] using hK

lemma phase_modulate (lam b t x : ℝ) :
    phase lam (-b) x*realPhase (2*Real.pi*t*x)=phase lam (-(b+t)) x := by
  simp only [phase,realPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mode_modulate {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (t : ℝ) :
    ∑ k : Fin N, modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)=
    ∑ i, (c i*realPhase (2*Real.pi*N*d i))*
      ∑ k : Fin N, g i ((k : ℝ)/N)*phase (lam i/N) (-(b i+t)) k := by
  simp only [modeSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (c i*realPhase (2*Real.pi*N*d i))*(g i ((k : ℝ)/N)*
      (phase (lam i/N) (-b i) k*realPhase (2*Real.pi*t*k))) := by ring
    _ = _ := by rw [phase_modulate]

end
end AsymptoticallyMinimalLittlewood.Sampling

end OAI

end

/-! ## OAI.Analysis.Littlewood.BlockSampling -/

/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/

section

set_option maxHeartbeats 1600000

namespace OAI

universe uP uJ uI

namespace AsymptoticallyMinimalLittlewood.Cutoff
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ContDiff

theorem block_cutoffs {H : ℕ} (hH : 1≤H) {δ : ℝ} (hδ : 0<δ) :
    ∃ χ : Fin H → ℝ → ℝ,
      (∀ h, ContDiff ℝ ∞ (χ h)) ∧ (∀ h, HasCompactSupport (χ h)) ∧
      (∀ h, tsupport (χ h)⊆Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H)) ∧
      (∀ h x, 0≤χ h x ∧ χ h x≤1) ∧
      1-δ < ∑ h, ∫ x : ℝ, (χ h x)^2 := by
  obtain ⟨g,hgs,hgc,⟨α,hα0,hα,hga⟩,hgb,hgm⟩ := unit_cutoff hδ
  have hH0 : 0<(H : ℝ) := by exact_mod_cast (show 0<H by omega)
  let χ (h : Fin H) (x : ℝ) := g ((H : ℝ)*x-((h : ℝ)+1/2))
  have hcomp (h : Fin H) : HasCompactSupport (χ h) := by
    exact hgc.comp_homeomorph ((Homeomorph.mulLeft₀ (H : ℝ) hH0.ne').trans
      (Homeomorph.subRight ((h : ℝ)+1/2)))
  have hsupp (h : Fin H) : tsupport (χ h)⊆Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H) := by
    intro x hx
    have hh : (H : ℝ)*x-((h : ℝ)+1/2)∈tsupport g :=
      tsupport_comp_subset_preimage g (f := fun x : ℝ ↦ (H : ℝ)*x-((h : ℝ)+1/2)) (by fun_prop) hx
    obtain ⟨hx1,hx2⟩ := hga hh
    constructor
    · rw [div_lt_iff₀ hH0]; nlinarith
    · rw [lt_div_iff₀ hH0]; nlinarith
  have hint (h : Fin H) : (∫ x : ℝ, (χ h x)^2)=(∫ x : ℝ, g x^2)/(H : ℝ) := by
    change (∫ x : ℝ, g ((H : ℝ)*x-((h : ℝ)+1/2))^2)=_
    rw [Measure.integral_comp_mul_left (fun x : ℝ ↦ g (x-((h : ℝ)+1/2))^2) (H : ℝ),
      integral_sub_right_eq_self (fun x : ℝ ↦ g x^2),abs_inv,abs_of_pos hH0]
    simp only [smul_eq_mul]
    ring
  refine ⟨χ,(fun h ↦ hgs.comp (by fun_prop)),hcomp,hsupp,(fun h x ↦ hgb _),?_⟩
  simp_rw [hint]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hH0.ne'] using hgm

lemma block_support_unit {H : ℕ} (hH : 1≤H) (h : Fin H) {χ : ℝ → ℝ}
    (hs : tsupport χ⊆Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H)) :
    tsupport χ⊆Ioo (0:ℝ) 1 := by
  intro x hx
  obtain ⟨h1,h2⟩ := hs hx
  have hH0 : 0<(H : ℝ) := by exact_mod_cast (show 0<H by omega)
  have hh0 : 0≤(h : ℝ) := by positivity
  have hh1 : (h : ℝ)+1≤H := by exact_mod_cast (show h.val+1≤H by omega)
  exact ⟨lt_of_le_of_lt (div_nonneg hh0 hH0.le) h1,
    lt_of_lt_of_le h2 ((div_le_one hH0).mpr hh1)⟩

lemma blocks_disjoint {H : ℕ} (hH : 1≤H) (χ : Fin H → ℝ → ℝ)
    (hs : ∀ h, tsupport (χ h)⊆Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H))
    {i j : Fin H} (hij : i≠j) (x : ℝ) : χ i x*χ j x=0 := by
  apply mul_eq_zero.mpr
  by_contra hn
  push Not at hn
  have hi := hs i (subset_tsupport _ hn.1)
  have hj := hs j (subset_tsupport _ hn.2)
  have hH0 : 0<(H : ℝ) := by exact_mod_cast (show 0<H by omega)
  have h1 := (div_lt_iff₀ hH0).mp hi.1
  have h2 := (lt_div_iff₀ hH0).mp hi.2
  have h3 := (div_lt_iff₀ hH0).mp hj.1
  have h4 := (lt_div_iff₀ hH0).mp hj.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with ht | ht
  · have hh : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show i.val+1≤j.val by omega)
    linarith
  · have hh : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    linarith

end
end AsymptoticallyMinimalLittlewood.Cutoff

namespace AsymptoticallyMinimalLittlewood.Packing
noncomputable section
open scoped BigOperators

lemma circle_int_zero (l : ℤ) : ((l : ℝ) : UnitAddCircle)=0 :=
  (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨l,by simp⟩

lemma center_mem_interval (a : UnitAddCircle) {w : ℝ} (hw : 0≤w) :
    a∈circleInterval a w := ⟨0,by simpa using (div_nonneg hw (by norm_num : (0:ℝ)≤2)),by simp⟩

lemma disjoint_centers_noninteger {a b u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hd : Disjoint (circleInterval (a : UnitAddCircle) u) (circleInterval (b : UnitAddCircle) v)) :
    ∀ l : ℤ, (l : ℝ)≠a-b := by
  intro l hl
  have he : (a : UnitAddCircle)=(b : UnitAddCircle) := by
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub,← hl,circle_int_zero]
  exact Set.disjoint_left.mp hd (center_mem_interval _ hu) (he ▸ center_mem_interval _ hv)

lemma block_center_distance {H : ℕ} (hH : 1≤H) (h : Fin H) {x : ℝ}
    (hx : x∈Set.Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H)) :
    |x-((h : ℝ)+1/2)/H|<1/(2*H) := by
  have hH0 : 0<(H : ℝ) := by exact_mod_cast (show 0<H by omega)
  have he1 : (h : ℝ)/H-((h : ℝ)+1/2)/H= -(1/(2*H)) := by ring
  have he2 : ((h : ℝ)+1)/H-((h : ℝ)+1/2)/H=1/(2*H) := by ring
  rw [abs_lt]
  constructor <;> linarith only [hx.1,hx.2,he1,he2]

lemma stationary_in_interval {H : ℕ} (hH : 1≤H) (h : Fin H) (a t lam : ℝ)
    (hlam : lam≠0) (l : ℤ) {g : ℝ → ℂ}
    (hg : tsupport g⊆Set.Ioo ((h : ℝ)/H) (((h : ℝ)+1)/H))
    (hn : g (((l : ℝ)-(a-lam*((h : ℝ)+1/2)/H+t))/lam)≠0) :
    (-t : UnitAddCircle)∈circleInterval (a : UnitAddCircle) (|lam|/H) ∧
      |(l : ℝ)-t-a|< |lam|/(2*H) := by
  have hx := block_center_distance hH h (hg (subset_tsupport _ hn))
  have he : ((l : ℝ)-(a-lam*((h : ℝ)+1/2)/H+t))/lam-((h : ℝ)+1/2)/H=
      ((l : ℝ)-t-a)/lam := by field_simp; ring
  rw [he,abs_div] at hx
  have hab : |(l : ℝ)-t-a|< |lam|/(2*H) := by
    have hh := (div_lt_iff₀ (abs_pos.mpr hlam)).mp hx
    simpa only [one_div_mul_eq_div] using hh
  refine ⟨⟨(l : ℝ)-t-a,by simpa only [div_div,mul_comm (H : ℝ) 2] using hab.le,?_⟩,hab⟩
  rw [← AddCircle.coe_add,show a+((l : ℝ)-t-a)=(l : ℝ)-t by ring,
    AddCircle.coe_sub,circle_int_zero,zero_sub]

lemma stationary_unique {P : Type uP} {H : ℕ} (hH : 1≤H)
    (block : P → Fin H) (g : P → ℝ → ℂ) (a lam : P → ℝ)
    (hlam : ∀ i, lam i≠0) (hwidth : ∀ i, |lam i|/(H : ℝ)<1)
    (hgi : ∀ i, tsupport (g i)⊆Set.Ioo ((block i : ℝ)/H) (((block i : ℝ)+1)/H))
    (hd : ∀ i j, i≠j → Disjoint (circleInterval (a i : UnitAddCircle) (|lam i|/H))
      (circleInterval (a j : UnitAddCircle) (|lam j|/H))) :
    ∀ t : ℝ, ∀ i j : P, ∀ l m : ℤ,
      g i (((l : ℝ)-(a i-lam i*((block i : ℝ)+1/2)/H+t))/lam i)≠0 →
      g j (((m : ℝ)-(a j-lam j*((block j : ℝ)+1/2)/H+t))/lam j)≠0 →
      i=j ∧ l=m := by
  intro t i j l m hi hj
  have h1 := stationary_in_interval hH (block i) (a i) t (lam i) (hlam i) l (hgi i) hi
  have h2 := stationary_in_interval hH (block j) (a j) t (lam j) (hlam j) m (hgi j) hj
  have hij : i=j := by
    by_contra hn
    exact Set.disjoint_left.mp (hd i j hn) h1.1 h2.1
  subst j
  refine ⟨rfl,?_⟩
  have hm : |((l-m : ℤ) : ℝ)|<1 := by
    have hh := abs_sub ((l : ℝ)-t-a i) ((m : ℝ)-t-a i)
    rw [show (l : ℝ)-t-a i-((m : ℝ)-t-a i)=(l : ℝ)-m by ring] at hh
    push_cast
    calc
      _ ≤ |(l : ℝ)-t-a i|+|(m : ℝ)-t-a i| := hh
      _ < |lam i|/H := by linarith [h1.2,h2.2,show |lam i|/(2*H)= (|lam i|/H)/2 by ring]
      _ < 1 := hwidth i
  have hz : |l-m|<1 := by exact_mod_cast hm
  have := abs_lt.mp hz
  omega

end
end AsymptoticallyMinimalLittlewood.Packing

namespace AsymptoticallyMinimalLittlewood
noncomputable section
open scoped BigOperators ComplexConjugate
open Complex UnitAddTorus
namespace Sampling
open QuadraticTail

lemma mFourier_lift {J : Type uJ} [Fintype J] (a : J → ℤ) (y : J → ℝ) :
    mFourier a (fun j ↦ (y j : UnitAddCircle))=
      realPhase (2*Real.pi*∑ j, (a j : ℝ)*y j) := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold realPhase
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mFourier_chirp {J : Type uJ} [Fintype J] (a : J → ℤ) (θ v : J → ℝ)
    {N : ℕ} (hN : 0<N) (k : Fin N) (x : ℝ) :
    mFourier a (fun j ↦ (((k : ℝ)*θ j+(N : ℝ)/2*v j*((k : ℝ)/N-x)^2 : ℝ) : UnitAddCircle))=
      realPhase (2*Real.pi*N*((∑ j, (a j : ℝ)*v j)*x^2/2))*
        phase ((∑ j, (a j : ℝ)*v j)/N)
          (-((∑ j, (a j : ℝ)*θ j)-(∑ j, (a j : ℝ)*v j)*x)) k := by
  rw [mFourier_lift]
  have hNr : (N : ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsum : (∑ j, (a j : ℝ)*((k : ℝ)*θ j+(N : ℝ)/2*v j*((k : ℝ)/N-x)^2))=
      (k : ℝ)*(∑ j, (a j : ℝ)*θ j)+(N : ℝ)/2*((k : ℝ)/N-x)^2*(∑ j, (a j : ℝ)*v j) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum,realPhase,realPhase,phase,← Complex.exp_add]
  congr 1
  push_cast
  have hn : (N : ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp
  ring

lemma signed_fourier_sum {I : Type uI} {J : Type uJ} [Fintype I] [Fintype J]
    (a : I → J → ℤ) (c : I → ℂ) (y : J → UnitAddCircle) :
    (∑ ei : Bool × I, (if ei.1 then c ei.2 else conj (c ei.2))*
      mFourier (if ei.1 then a ei.2 else -a ei.2) y)=
      (∑ i, c i*mFourier (a i) y)+conj (∑ i, c i*mFourier (a i) y) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.false_eq_true,
    ite_false,mFourier_neg,map_sum,map_mul]

end Sampling
end
end AsymptoticallyMinimalLittlewood

end OAI

end

/-! ## RankOne.Data -/

/-!
# The finite approximation problem

An offset determines the position of a copy of the old tower within one
column. The polynomial for that column need only be close to the chosen
monomial after multiplication by 1 − z. Each error has a bound independent
of z. The bound on their sum will survive multiplication by the polynomial
of every earlier tower.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne
open Finset

/-- The coefficients on a subcolumn, before rounding. -/
def poly (M : ℕ) (u : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range M, u i * z^i

def sc (N : ℕ) : ℂ := 1/(Real.sqrt N : ℂ)

/-- Finite input. The first variable carries the offset, the second
the arithmetic progression. The error bound is independent of z. -/
structure Good (ε : ℝ) (M N : ℕ) where
  offset : Fin N → ℕ
  small : ∀ k, offset k < M
  model : Fin N → ℕ → ℂ
  loss : Fin N → ℝ
  bound : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
    ‖sc N * ∑ k : Fin N, poly M (model k) z * w^(k:ℕ)‖ ≤ 1+ε
  error : ∀ k, ∀ z : ℂ, ‖z‖ = 1 →
    ‖(1-z)*(z^(offset k)-poly M (model k) z)‖^2 ≤ loss k
  mean : (∑ k, loss k) ≤ N*ε

def FiniteInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, Nonempty (Good ε M N)

end RankOne

end
end

/-! ## RankOne.Trial -/

/-!
# A finite sequence of choices on a torus

Think of R i as the mass left after i choices. The i-th drop R i − R (i+1)
has a predictable term p R i. Subtracting it gives the centered coefficient
(1 − p) R i − R (i+1). Its Fourier modes carry the label i.

To choose the next residual A, start at (1 − p) R and use fresh cosine
coordinates to add A (R − A) cos θ. The mixed moment with R stays fixed.
Every update increases the second moment by half the mean square of
A (R − A). The estimate in Trial.gain forces the defect to become small
in finitely many updates. The induction in scheme_exists then controls
the total coefficient energy and the last residual at once.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Complex UnitAddTorus
open scoped Topology ComplexConjugate
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Tor (n : ℕ) := Fin n → UnitAddCircle
abbrev Freq (n : ℕ) := Fin n → ℤ

/-- Residual mass after i steps. The first success has mass R i - R (i+1). -/
def Decreasing (M : ℕ) (R : ℕ → ℝ) : Prop :=
  R 0 = 1 ∧ (∀ i, 0 ≤ R i ∧ R i ≤ 1) ∧ ∀ i < M, R (i+1) ≤ R i

def centered (p : ℝ) (R : ℕ → ℝ) (i : ℕ) : ℝ := (1-p)*R i - R (i+1)

abbrev TowerFn (n : ℕ) := ℕ → Tor n → ℝ

def coeff {n : ℕ} (p : ℝ) (R : TowerFn n) (i : ℕ) (y : Tor n) : ℝ :=
  centered p (fun j ↦ R j y) i

def Trig {n : ℕ} (A : Tor n → ℝ) : Prop :=
  (fun y ↦ (A y : ℂ)) ∈ spectrumSpan (fun _ ↦ True)

def Tagged {n : ℕ} (L : Freq n → ℕ) (i : ℕ) (A : Tor n → ℝ) : Prop :=
  (fun y ↦ (A y : ℂ)) ∈ spectrumSpan (fun s ↦ primitive n s ∧ L s = i)

variable {n M : ℕ} {p : ℝ}

def extTag (M : ℕ) (L : Freq n → ℕ) (s : Freq (n+1)) : ℕ :=
  if s 0 = 0 then L (Fin.tail s) else M

lemma Trig.one (n : ℕ) : Trig (n := n) (fun _ ↦ 1) := by
  simpa only [Trig,Complex.ofReal_one,Pi.one_def] using allSpectrum_one n

lemma Trig.sub {A B : Tor n → ℝ} (ha : Trig A) (hb : Trig B) :
    Trig (fun x ↦ A x - B x) := by
  simp only [Trig, Complex.ofReal_sub]
  exact (spectrumSpan (fun _ ↦ True)).sub_mem ha hb

lemma Trig.mul {A B : Tor n → ℝ} (ha : Trig A) (hb : Trig B) :
    Trig (fun x ↦ A x * B x) := by
  simp only [Trig, Complex.ofReal_mul]
  exact allSpectrum_mul ha hb

lemma Trig.smul {A : Tor n → ℝ} (ha : Trig A) (t : ℝ) :
    Trig (fun x ↦ t * A x) := by
  simp only [Trig, Complex.ofReal_mul]
  exact (spectrumSpan (fun _ ↦ True)).smul_mem (t : ℂ) ha

lemma Trig.lift {A : Tor n → ℝ} (ha : Trig A) :
    Trig (n := n+1) (fun x ↦ A (Fin.tail x)) := by
  have ho := spectrumSpan_lift (Q := fun _ ↦ True) 0 (fun _ _ ↦ trivial) ha
  simpa only [fourier_zero, one_mul, Trig] using ho

lemma Tagged.lift {L : Freq n → ℕ} {i : ℕ} {A : Tor n → ℝ} (ha : Tagged L i A) :
    Tagged (extTag M L) i (fun x ↦ A (Fin.tail x)) := by
  have ho := spectrumSpan_lift (Q := fun s ↦ primitive (n+1) s ∧ extTag M L s = i)
    0 (fun s hs ↦ by simp [primitive,extTag,hs.1,hs.2]) ha
  simpa only [fourier_zero, one_mul, Tagged] using ho

lemma Tagged.trig {L : Freq n → ℕ} {i : ℕ} {A : Tor n → ℝ} (ha : Tagged L i A) :
    Trig A := spectrumSpan_mono (Q := fun _ ↦ True) (fun _ _ ↦ trivial) ha

lemma Tagged.sub {L : Freq n → ℕ} {i : ℕ} {A B : Tor n → ℝ}
    (ha : Tagged L i A) (hb : Tagged L i B) : Tagged L i (fun x ↦ A x - B x) := by
  simp only [Tagged, Complex.ofReal_sub]
  exact (spectrumSpan _).sub_mem ha hb

lemma Trig.perturb {A : Tor n → ℝ} (ha : Trig A) (L : Freq n → ℕ) (M : ℕ) :
    Tagged (extTag M L) M (fun x ↦ A (Fin.tail x) * cosine (x 0)) := by
  let Q := fun s ↦ primitive (n+1) s ∧ extTag M L s = M
  have hp := spectrumSpan_lift (Q := Q) 1 (fun s _ ↦ by simp [Q, primitive, extTag]) ha
  have hm := spectrumSpan_lift (Q := Q) (-1) (fun s _ ↦ by simp [Q, primitive, extTag]) ha
  unfold Tagged
  convert (spectrumSpan Q).smul_mem (1/2:ℂ) ((spectrumSpan Q).add_mem hp hm) using 1
  ext x
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.ofReal_mul,cosine_cast]
  ring

structure Scheme (p : ℝ) (M : ℕ) where
  n : ℕ
  R : TowerFn n
  tag : Freq n → ℕ
  dec : ∀ y, Decreasing M (fun i ↦ R i y)
  cont : ∀ i, Continuous (R i)
  trig : ∀ i, Trig (R i)
  spec : ∀ i < M, Tagged tag i (coeff p R i)

def sqMass (f : Tor n → ℝ) : ℝ := ∫ x, f x ^ 2

lemma sqMass_lift {f : Tor n → ℝ} (hf : Continuous f) :
    sqMass (n := n+1) (fun x ↦ f (Fin.tail x)) = sqMass f := by
  unfold sqMass
  rw [integral_pi_cons_rev _ (by fun_prop)]
  simp

namespace Scheme

def E (S : Scheme p M) := ∑ i ∈ Finset.range M, sqMass (coeff p S.R i)
def B (S : Scheme p M) := sqMass (S.R M)

@[fun_prop]
lemma cont_coeff (S : Scheme p M) (i : ℕ) : Continuous (coeff p S.R i) := by
  unfold coeff centered
  have := S.cont
  fun_prop

abbrev lift (S : Scheme p M) : Scheme p M where
  n := S.n+1
  R i x := S.R i (Fin.tail x)
  tag := extTag M S.tag
  dec x := S.dec (Fin.tail x)
  cont i := (S.cont i).comp (by fun_prop)
  trig i := (S.trig i).lift
  spec i hi := (S.spec i hi).lift

@[simp] lemma lift_E (S : Scheme p M) : S.lift.E = S.E := by
  apply Finset.sum_congr rfl
  intro i _
  exact sqMass_lift (S.cont_coeff i)

@[simp] lemma lift_B (S : Scheme p M) : S.lift.B = S.B := sqMass_lift (S.cont M)

def zero (p : ℝ) : Scheme p 0 where
  n := 0
  R _ _ := 1
  tag _ := 0
  dec y := ⟨rfl,fun _ ↦ ⟨zero_le_one,le_rfl⟩,by simp⟩
  cont _ := continuous_const
  trig _ := Trig.one _
  spec := by simp

end Scheme

/-- Extend a scheme by proposing a new residual A in [0,R M].
The mixed moment stays fixed as we polarize the proposal. -/
structure Trial (p : ℝ) (M : ℕ) where
  S : Scheme p M
  A : Tor S.n → ℝ
  ca : Continuous A
  ta : Trig A
  bounds : ∀ y, 0 ≤ A y ∧ A y ≤ S.R M y
  cov : (∫ x, S.R M x * A x) = (1-p) * S.B
  spec : Tagged S.tag M (fun y ↦ (1-p) * S.R M y - A y)

namespace Trial

def start (S : Scheme p M) (hp : 0 < p) (hp' : p < 1) : Trial p M where
  S := S
  A x := (1-p)*S.R M x
  ca := continuous_const.mul (S.cont M)
  ta := (S.trig M).smul _
  bounds y := by
    have h := ((S.dec y).2.1 M).1
    have : 0 ≤ S.R M y := h
    exact ⟨mul_nonneg (by linarith) this, mul_le_of_le_one_left this (by linarith)⟩
  cov := by
    unfold Scheme.B sqMass
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  spec := by
    simp only [Tagged,sub_self,Complex.ofReal_zero]
    exact (spectrumSpan _).zero_mem

def finish (T : Trial p M) : Scheme p (M+1) where
  n := T.S.n
  tag := T.S.tag
  R i := if i = M+1 then T.A else T.S.R i
  dec y := by
    refine ⟨by simpa using (T.S.dec y).1, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact ⟨(T.bounds y).1,(T.bounds y).2.trans (((T.S.dec y).2.1 M).2)⟩
      · exact (T.S.dec y).2.1 i
    · intro i hi
      by_cases h : i = M
      · subst i
        simpa using (T.bounds y).2
      · simp only [ite_eq_right (show i+1 ≠ M+1 by omega), ite_eq_right (show i ≠ M+1 by omega)]
        exact (T.S.dec y).2.2 i (by omega)
  cont i := by split; exact T.ca; exact T.S.cont _
  trig i := by split; exact T.ta; exact T.S.trig _
  spec i hi := by
    unfold coeff centered
    by_cases h : i = M
    · subst i
      simpa [coeff, centered] using T.spec
    · simp only [ite_eq_right (show i+1 ≠ M+1 by omega),ite_eq_right (show i ≠ M+1 by omega)]
      exact T.S.spec i (show i < M by omega)

def defect (T : Trial p M) (y : Tor T.S.n) := T.A y * (T.S.R M y - T.A y)

@[fun_prop] lemma cont_defect (T : Trial p M) : Continuous T.defect :=
  T.ca.mul ((T.S.cont M).sub T.ca)

def advance (T : Trial p M) : Trial p M where
  S := T.S.lift
  A x := T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0)
  ca := (T.ca.comp (by fun_prop)).add
    ((T.cont_defect.comp (by fun_prop)).mul (cosine_continuous.comp (continuous_apply 0)))
  ta := by
    have h := (T.ta.mul ((T.S.trig M).sub T.ta)).perturb T.S.tag M
    have ha := T.ta.lift
    unfold Trig at *
    simp only [Complex.ofReal_add]
    exact (spectrumSpan _).add_mem ha h.trig
  bounds x := by
    let y := Fin.tail x
    have hb := T.bounds y
    have hr : T.S.R M y ≤ 1 := ((T.S.dec y).2.1 M).2
    have hd : 0 ≤ T.defect y := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
    have h1 : T.defect y ≤ T.A y := mul_le_of_le_one_right hb.1 (by linarith)
    have h2 : T.defect y ≤ T.S.R M y - T.A y :=
      mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (hb.2.trans hr)
    have hc := abs_le.mp (cosine_abs_le (x 0))
    change 0 ≤ T.A y + T.defect y * cosine (x 0) ∧ _ ≤ T.S.R M y
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc.1 hd,
      mul_le_mul_of_nonneg_left hc.2 hd]
  cov := by
    rw [Scheme.lift_B, ← T.cov]
    have hx : Continuous (fun x : Tor (T.S.n+1) ↦ T.S.R M (Fin.tail x) *
        (T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0))) := by
      have := T.S.cont M
      have := T.ca
      fun_prop
    rw [integral_pi_cons_rev _ hx]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [Fin.tail_cons,Fin.cons_zero,integral_const_mul,integral_cosine_linear]
  spec := by
    have h := (T.ta.mul ((T.S.trig M).sub T.ta)).perturb T.S.tag M
    have g := (T.spec.lift (M := M)).sub h
    simpa only [Scheme.lift,defect,sub_add_eq_sub_sub] using g

theorem finish_E (T : Trial p M) :
    T.finish.E = T.S.E + (sqMass T.A - (1-p)^2*T.S.B) := by
  unfold Scheme.E
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : coeff p T.finish.R i = coeff p T.S.R i := by
      funext x
      simp [coeff,centered,finish,show i ≠ M by omega,show i ≠ M+1 by omega]
    rw [he]
    rfl
  · have hz (x : Tor T.S.n) : coeff p T.finish.R M x ^ 2 =
        T.A x ^ 2 + (1-p)^2 * T.S.R M x ^ 2 - 2*(1-p) * (T.S.R M x * T.A x) := by
      simp [coeff,centered,finish]
      ring
    have ha := T.ca
    have hr := T.S.cont M
    change (∫ x : Tor T.S.n, coeff p T.finish.R M x ^ 2) = _
    simp_rw [hz]
    rw [integral_sub,integral_add,integral_const_mul, integral_const_mul,T.cov]
    · unfold sqMass Scheme.B sqMass
      ring
    all_goals apply integrable_cont; fun_prop

theorem defect_mean (T : Trial p M) :
    (∫ x, T.defect x) = (1-p)*T.S.B - sqMass T.A := by
  have h (x) : T.defect x = T.S.R M x*T.A x - T.A x^2 := by unfold defect; ring
  simp_rw [h]
  rw [integral_sub, T.cov]
  · rfl
  · exact integrable_cont ((T.S.cont M).mul T.ca)
  · exact integrable_cont (T.ca.pow 2)

theorem sq_le (T : Trial p M) : sqMass T.A ≤ (1-p)*T.S.B := by
  apply sub_nonneg.mp
  rw [← T.defect_mean]
  exact integral_nonneg fun x ↦ mul_nonneg (T.bounds x).1 (sub_nonneg.mpr (T.bounds x).2)

theorem sq_le_one (T : Trial p M) : sqMass T.A ≤ 1 := by
  calc
    _ ≤ ∫ _ : Tor T.S.n, (1:ℝ) := by
      apply integral_mono (integrable_cont (T.ca.pow 2)) (integrable_const _)
      intro y
      have h : T.A y ≤ 1 := (T.bounds y).2.trans (((T.S.dec y).2.1 M).2)
      simpa using pow_le_one₀ (T.bounds y).1 h (n := 2)
    _ = 1 := by simp

lemma jensen_square {f : Tor n → ℝ} (hf : Continuous f) :
    (∫ x, f x)^2 ≤ sqMass f := by
  let a := ∫ x, f x
  have h0 : (0:ℝ) ≤ ∫ x, (f x-a)^2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h (x) : (f x-a)^2 = f x^2 - 2*a*f x + a^2 := by ring
  simp_rw [h] at h0
  rw [integral_add, integral_sub, integral_const_mul, integral_const] at h0
  · simp only [probReal_univ,smul_eq_mul,one_mul] at h0
    unfold sqMass
    dsimp [a] at h0
    nlinarith
  all_goals apply integrable_cont; fun_prop

theorem gain (T : Trial p M) :
    sqMass T.A + ((1-p)*T.S.B - sqMass T.A)^2/2 ≤ sqMass T.advance.A := by
  have hc := T.ca
  have hg : sqMass T.advance.A = sqMass T.A + sqMass T.defect / 2 := by
    unfold sqMass
    let F := fun x : Tor (T.S.n+1) ↦ T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0)
    have cf : Continuous F := T.advance.ca
    change (∫ x, (F x)^2) = _
    rw [integral_pi_cons_rev (fun x ↦ F x ^ 2) (by fun_prop)]
    simp only [F, Fin.tail_cons, Fin.cons_zero, integral_cosine_square]
    rw [integral_add,integral_div]
    · exact integrable_cont (hc.pow 2)
    · exact integrable_cont ((T.cont_defect.pow 2).div_const 2)
  rw [hg, ← T.defect_mean]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (jensen_square T.cont_defect) (by norm_num))

/-- A finite number of fresh coordinates makes the mixed moment of
the two new pieces as small as desired. -/
theorem polarize (T : Trial p M) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Trial p M, U.S.E = T.S.E ∧ U.S.B = T.S.B ∧
        (1-p)*U.S.B - sqMass U.A ≤ ε := by
  by_contra! h
  have grow (j : ℕ) : ∃ U : Trial p M, U.S.E = T.S.E ∧ U.S.B = T.S.B ∧
      j * (ε^2/2) ≤ sqMass U.A := by
    induction j with
    | zero =>
      refine ⟨T,rfl,rfl,?_⟩
      simp only [Nat.cast_zero,zero_mul]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    | succ j ih =>
      obtain ⟨U,he,hb,hs⟩ := ih
      have hd := h U he hb
      refine ⟨U.advance, U.S.lift_E.trans he, U.S.lift_B.trans hb, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add hs (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hd.le 2)
        (by norm_num))).trans U.gain
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(ε^2/2))
  obtain ⟨U,_,_,hu⟩ := grow j
  exact (not_lt.mpr (hu.trans U.sq_le_one)) ((div_lt_iff₀ (by positivity : 0 < ε^2/2)).mp hj)

end Trial

lemma scheme_exists (hp : 0 < p) (hp' : p < 1) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ S : Scheme p M, S.B ≤ (1-p)^M ∧
      1-p - M*(2*ε) ≤ S.E + (1-p)*S.B ∧ S.E + (1-p)*S.B ≤ 1-p := by
  induction M with
  | zero =>
    refine ⟨Scheme.zero p,?_⟩
    have hB : (Scheme.zero p).B = 1 := by
      change (∫ _ : Tor 0, (1:ℝ)^2) = 1
      simp [integral_const]
    rw [hB]
    simp [Scheme.E]
  | succ M ih =>
    obtain ⟨S,hb,hl,hu⟩ := ih
    obtain ⟨T,he,hb',hf⟩ := (Trial.start S hp hp').polarize hε
    change T.S.E = S.E at he
    change T.S.B = S.B at hb'
    have h1 := T.sq_le
    rw [hb'] at h1 hf
    have hB : T.finish.B = sqMass T.A := by simp [Scheme.B,Trial.finish]
    refine ⟨T.finish,?_⟩
    rw [hB,T.finish_E,hb',he,pow_succ',Nat.cast_succ]
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left hb (by linarith)),?_,?_⟩
    · have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2-p by linarith)
      nlinarith [mul_pos hp hε]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2-p by linarith)]

/-- M is chosen after the requested precision, independently of the tower.
The upper bound on M p² controls the worst possible coefficient loss at
a single sampled point. -/
theorem choose_parameters {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/20) :
    ∃ (M : ℕ) (p : ℝ), 0 < M ∧ 0 < p ∧ p ≤ δ ∧ M*p^2 ≤ δ ∧ (1-p)^M ≤ δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ^3)
  have hM' : 0 < (M:ℝ) := lt_trans (by positivity) hM
  let p : ℝ := 1/δ/M
  have hp : 0 < p := by unfold p; positivity
  have hpm : (M:ℝ)*p = 1/δ := by dsimp [p]; field_simp
  have hp2 : p ≤ δ^2 := by
    unfold p
    rw [div_le_iff₀ hM']
    have hh := (div_lt_iff₀ (by positivity : 0 < δ^3)).mp hM
    rw [div_le_iff₀ hδ]
    linarith
  have hpd : p ≤ δ := hp2.trans (by nlinarith)
  refine ⟨M,p,by exact_mod_cast hM',hp,hpd,?_,?_⟩
  · rw [sq,← mul_assoc,hpm,one_div,inv_mul_le_iff₀ hδ]
    nlinarith
  have h0 : 0 ≤ 1-p := by linarith
  have hv : 1/δ ≤ (1+p)^M := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ p by linarith) M
    linarith
  calc
    _ = δ * (1/δ) * (1-p)^M := by field_simp
    _ ≤ δ * (1+p)^M * (1-p)^M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hδ.le) (pow_nonneg h0 _)
    _ = δ * ((1+p)*(1-p))^M := by rw [mul_pow,← mul_assoc]
    _ ≤ δ := mul_le_of_le_one_right hδ.le
      (pow_le_one₀ (mul_nonneg (by linarith) h0) (by nlinarith))

theorem input_exists {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/20) :
    ∃ (M : ℕ) (p : ℝ) (S : Scheme p M), 0 < M ∧ 0 < p ∧ p ≤ δ ∧ M*p^2 ≤ δ ∧
      1-3*δ ≤ S.E ∧ S.E ≤ 1 := by
  obtain ⟨M,p,hm,hp,hpd,hmp,ht⟩ := choose_parameters hδ hd
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  obtain ⟨S,hb,hl,hu⟩ := scheme_exists hp (by linarith) (show 0 < δ/(2*M) by positivity) M
  rw [show (M:ℝ)*(2*(δ/(2*M))) = δ by field_simp] at hl
  have hB : 0 ≤ S.B := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨M,p,S,hm,hp,hpd,hmp,?_,?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) hB]

end RankOne

end
end

/-! ## RankOne.Labels -/

/-!
# Keep the labels when joining the Fourier supports

A primitive frequency and its negative have the same label. Choose one
of them by a sign convention. Parseval now gives a factor of two, while
the label recovers the separate real polynomials from their common sum.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Complex UnitAddTorus
open scoped Topology ComplexConjugate
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Finset

def select {I : Type} (label : I → ℕ) (c : I → ℂ) (i : ℕ) (s : I) : ℂ :=
  if label s = i then c s else 0

namespace Half

lemma tagged_energy {n : ℕ} (f₀ : Tor n → ℝ) (hc : Continuous f₀) (c : (Fin n → ℤ) →₀ ℂ)
    (he : ∀ x, (f₀ x : ℂ) = ∑ s ∈ c.support, c s*mFourier s x) :
    (∑ s ∈ c.support, ‖c s‖^2) = sqMass f₀ := by
  classical
  let f : C((Fin n → UnitAddCircle),ℂ) := ⟨fun x ↦ (f₀ x : ℂ), by fun_prop⟩
  have hf : ∀ s, mFourierCoeff f s = c s := by
    intro s
    convert coeff_finite_sum c s using 1
    exact congrArg (fun g ↦ mFourierCoeff g s) (funext he)
  have hh := parseval_continuous f
  simp_rw [hf] at hh
  have he' : (∫ x, ‖f x‖^2) = sqMass f₀ := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he'] at hh
  have hs : HasSum (fun s ↦ ‖c s‖^2) (∑ s ∈ c.support, ‖c s‖^2) :=
    hasSum_sum_of_ne_finset_zero (fun s hs ↦ by simp [Finsupp.notMem_support_iff.mp hs])
  exact hs.unique hh

lemma pairs {n : ℕ} (c : (Fin n → ℤ) →₀ ℂ)
    (S : Finset (Fin n → ℤ)) (hp : ∀ s ∈ S, positive n s)
    (hc : ∀ s, s ∈ c.support ↔ s ∈ S ∨ -s ∈ S)
    {E : Type} [AddCommMonoid E] (f : (Fin n → ℤ) → E) :
    ∑ s ∈ c.support, f s = ∑ s ∈ S, (f s+f (-s)) := by
  classical
  have hd : Disjoint S (S.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro s hs hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact positive_not_neg (hp t ht) (hp _ hs)
  have he : c.support = S ∪ S.image Neg.neg := by
    ext s
    simpa only [Finset.mem_union, Finset.mem_image, neg_eq_iff_eq_neg,
      exists_eq_right] using hc s
  rw [he, Finset.sum_union hd, Finset.sum_image (by
    intro x _ y _ h; exact neg_injective h), Finset.sum_add_distrib]

variable {n M : ℕ} {p : ℝ}

theorem single {f : Tor n → ℝ} (hf : Continuous f) {L : Freq n → ℕ} {i : ℕ}
    (hk : Tagged L i f) :
    ∃ (S : Finset (Freq n)) (a : Freq n → ℂ),
      (∀ s ∈ S, positive n s ∧ L s = i ∧ a s ≠ 0) ∧
      (∀ x, (f x : ℂ) = (∑ s ∈ S, a s*mFourier s x) + conj (∑ s ∈ S, a s*mFourier s x)) ∧
      2*∑ s ∈ S, ‖a s‖^2 = sqMass f := by
  classical
  obtain ⟨c,hs,he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hk
  have hp : ∀ s ∈ c.support, primitive n s ∧ L s = i :=
    fun s h ↦ ((Finsupp.mem_supported ℂ c).mp hs) h
  have hc (x) : (f x : ℂ) = ∑ s ∈ c.support, c s*mFourier s x := by
    have hh := congrFun he x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul] using hh.symm
  have hconj (s) : c (-s) = conj (c s) := by
    have ha (t : Freq n) : mFourierCoeff (fun x ↦ (f x : ℂ)) t = c t := by
      convert coeff_finite_sum c t using 1
      exact congrArg (fun g ↦ mFourierCoeff g t) (funext hc)
    simpa only [ha] using coeff_real_neg f s
  let S := c.support.filter (positive n)
  have hS (s) (ht : s ∈ S) := (Finset.mem_filter.mp ht).2
  have hsneg (s) : -s ∈ c.support ↔ s ∈ c.support := by
    simp only [Finsupp.mem_support_iff, hconj, map_ne_zero]
  have hSp (s) : s ∈ c.support ↔ s ∈ S ∨ -s ∈ S := by
    simp only [S, Finset.mem_filter, hsneg, ← and_or_left]
    exact ⟨fun h ↦ ⟨h, primitive_positive_or_neg (hp s h).1⟩,fun h ↦ h.1⟩
  refine ⟨S,c,?_,?_,?_⟩
  · intro s h
    have h' := (mem_filter.mp h).1
    exact ⟨hS s h, (hp s h').2, Finsupp.mem_support_iff.mp h'⟩
  · intro x
    rw [hc, pairs c S hS hSp, Finset.sum_add_distrib]
    simp only [map_sum, map_mul, hconj, mFourier_neg]
  · rw [← tagged_energy f hf c hc, pairs c S hS hSp]
    simp only [hconj, norm_conj]
    rw [Finset.sum_add_distrib]
    ring

theorem data (D : Scheme p M) (hD : 0 < D.E) :
    ∃ (S : Finset (Freq D.n)) (c : Freq D.n → ℂ),
      S.Nonempty ∧ (∀ s ∈ S, positive D.n s) ∧ (∀ s ∈ S, c s ≠ 0) ∧
      (∀ i < M, ∀ x, (coeff p D.R i x : ℂ) =
        (∑ s ∈ S, select D.tag c i s*mFourier s x)
        + conj (∑ s ∈ S, select D.tag c i s*mFourier s x)) ∧
      (∀ s ∈ S, D.tag s < M) ∧ 2*∑ s ∈ S, ‖c s‖^2 = D.E := by
  classical
  have ht (i : ℕ) (hi : i < M) := single (D.cont_coeff i) (D.spec i hi)
  choose! S a hS hpoly hE using ht
  let U := (range M).biUnion S
  let c (s : Freq D.n) := a (D.tag s) s
  have hU (s : Freq D.n) (hs : s ∈ U) :
      D.tag s < M ∧ s ∈ S (D.tag s) ∧ positive D.n s ∧ c s ≠ 0 := by
    obtain ⟨i,hi,hsi⟩ := mem_biUnion.mp hs
    have h := hS i (mem_range.mp hi) s hsi
    unfold c
    rw [h.2.1]
    exact ⟨mem_range.mp hi,hsi,h.1,h.2.2⟩
  have hd : Set.PairwiseDisjoint (↑(range M)) S := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro s hs ht
    exact hij (((hS i (mem_range.mp hi) s hs).2.1.symm).trans (hS j (mem_range.mp hj) s ht).2.1)
  have hsum : 2*∑ s ∈ U, ‖c s‖^2 = D.E := by
    unfold U Scheme.E
    rw [sum_biUnion hd,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← hE i (mem_range.mp hi)]
    congr 1
    apply sum_congr rfl
    intro s hs
    simp only [c,(hS i (mem_range.mp hi) s hs).2.1]
  have hu : U.Nonempty := by
    by_contra! h
    rw [h,sum_empty,mul_zero] at hsum
    exact hD.ne hsum
  refine ⟨U,c,hu,fun s h ↦ (hU s h).2.2.1,fun s h ↦ (hU s h).2.2.2,?_,
    fun s h ↦ (hU s h).1,hsum⟩
  intro i hi x
  have heq : (∑ s ∈ U, select D.tag c i s*mFourier s x) =
      ∑ s ∈ S i, a i s*mFourier s x := by
    rw [← sum_subset (show S i ⊆ U from fun s hs ↦ mem_biUnion.mpr ⟨i,mem_range.mpr hi,hs⟩)
      (f := fun s ↦ select D.tag c i s*mFourier s x) (by
        intro s hu hsi
        have h : D.tag s ≠ i := by
          intro h
          exact hsi (h ▸ (hU s hu).2.1)
        simp [select,h])]
    apply sum_congr rfl
    intro s hs
    simp [select,c,(hS i hi s hs).2.1]
  rw [heq]
  exact hpoly i hi x

end Half
end RankOne

end
end

/-! ## RankOne.Round -/

/-!
# Rounding a column to a single offset

The nonnegative drops of a decreasing residual have total mass at most
one. When their squared mass is close to one, a single drop carries most
of the mass. Multiplying the residual polynomial by 1 − z makes its
coefficients telescope. This controls the bias independently of the
number of labels. The resulting error can be summed over all columns.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open Finset
open scoped BigOperators

variable {M : ℕ} {p δ : ℝ}

def energy (M : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range M, ‖u i‖^2

def Fits (M : ℕ) (p δ : ℝ) (u : ℕ → ℂ) : Prop :=
  ∃ (R : ℕ → ℝ) (t : ℝ), Decreasing M R ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (∑ i ∈ range M, ‖u i - (↑(t * centered p R i) : ℂ)‖) ≤ δ

lemma poly_sub (M : ℕ) (u v : ℕ → ℂ) (z : ℂ) :
    poly M u z - poly M v z = poly M (fun i ↦ u i - v i) z := by
  simp [poly, sub_mul, sum_sub_distrib]

lemma poly_le (u : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly M u z‖ ≤ ∑ i ∈ range M, ‖u i‖ := by
  unfold poly
  apply (norm_sum_le _ _).trans
  simp [hz]

lemma poly_single {b : ℕ} (hb : b < M) (z : ℂ) :
    poly M (fun i ↦ if i = b then 1 else 0) z = z^b := by
  simp [poly,ite_mul,hb]

/-- A nonnegative decreasing coefficient sequence has first difference
of total variation at most twice its initial value. -/
lemma poly_monotone (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hdec : ∀ i < M, D (i+1) ≤ D i) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1-z) * poly M (fun i ↦ (D i : ℂ)) z‖ ≤ 2*D 0 := by
  have h (n : ℕ) (hn : n ≤ M) :
      ‖(1-z) * poly n (fun i ↦ (D i : ℂ)) z + (D n : ℂ)*z^n‖ ≤ 2*D 0 - D n := by
    induction n with
    | zero =>
      simp [poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd 0)]
      linarith
    | succ n ih =>
      have he :
          (1-z)*poly (n+1) (fun i ↦ (D i : ℂ)) z + (D (n+1) : ℂ)*z^(n+1) =
          ((1-z)*poly n (fun i ↦ (D i : ℂ)) z + (D n : ℂ)*z^n)
            + ((D (n+1) : ℂ) - D n)*z^(n+1) := by
        simp only [poly,sum_range_succ,pow_succ]
        ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_pow,hz,one_pow,mul_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hdec n hn))]
      linarith [ih (by omega)]
  have hh := norm_sub_le ((1-z)*poly M (fun i ↦ (D i : ℂ)) z + (D M : ℂ)*z^M) ((D M : ℂ)*z^M)
  rw [add_sub_cancel_right,norm_mul (D M : ℂ),norm_pow,hz,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hd M)] at hh
  linarith [h M le_rfl]

lemma round_mass (hM : 0 < M) (X : ℕ → ℝ) (hx : ∀ i < M, 0 ≤ X i)
    (hs : (∑ i ∈ range M, X i) ≤ 1) :
    ∃ b < M, (∑ i ∈ range M, ‖(if i = b then (1:ℂ) else 0) - X i‖) ≤
      2*(1 - ∑ i ∈ range M, X i ^ 2) := by
  classical
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range M) X (nonempty_range_iff.mpr hM.ne')
  have hb0 := hx b (mem_range.mp hb)
  have hb1 := (single_le_sum (f := X) (fun i h ↦ hx i (mem_range.mp h)) hb).trans hs
  have hen : (∑ i ∈ range M, X i ^ 2) ≤ X b := by
    calc
      _ ≤ ∑ i ∈ range M, X b * X i := sum_le_sum fun i hi ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax i hi) (hx i (mem_range.mp hi))
      _ = X b * (∑ i ∈ range M, X i) := (mul_sum _ _ _).symm
      _ ≤ X b := mul_le_of_le_one_right hb0 hs
  refine ⟨b,mem_range.mp hb,?_⟩
  have ht (i) (hi : i ∈ range M) :
      ‖(if i = b then (1:ℂ) else 0) - X i‖ =
        X i + if i = b then 1-2*X b else 0 := by
    by_cases he : i = b
    · subst i
      simp only [ite_true,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb1)]
      linarith
    · simp [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx i (mem_range.mp hi))]
  rw [sum_congr rfl ht, sum_add_distrib, sum_ite_eq' _ b]
  rw [ite_eq_left hb]
  linarith

lemma energy_cost (hδ : δ < 1/20) (hp : 0 < p) (hpd : p ≤ δ) (hmp : M*p^2 ≤ δ)
    {u : ℕ → ℂ} (X D : ℕ → ℝ)
    (hx : ∀ i < M, 0 ≤ X i ∧ X i ≤ 1) (hd : ∀ i, 0 ≤ D i ∧ D i ≤ p)
    (ha : (∑ i ∈ range M, ‖u i - ((X i - D i : ℝ) : ℂ)‖) ≤ δ) :
    energy M u ≤ (∑ i ∈ range M, X i^2) + 4*δ := by
  let e := fun i ↦ ‖u i - ((X i - D i : ℝ) : ℂ)‖
  have point (i) (hi : i ∈ range M) :
      ‖u i‖^2 ≤ X i^2 + p^2 + 3*e i := by
    have a := hx i (mem_range.mp hi)
    have b := hd i
    have hi' : |X i-D i| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have he : e i ≤ δ :=
      (single_le_sum (f := e) (fun i _ ↦ norm_nonneg _) hi).trans ha
    have hu : ‖u i‖ ≤ e i + |X i - D i| := by
      simpa only [e,Complex.norm_real,Real.norm_eq_abs,sub_add_cancel] using
        norm_add_le (u i - ((X i - D i : ℝ) : ℂ)) ((X i - D i : ℝ) : ℂ)
    have he' : 0 ≤ e i := norm_nonneg _
    have hh : ‖u i‖^2 - |X i-D i|^2 ≤ 3*e i := by
      rw [sq_sub_sq]
      calc
        _ ≤ (‖u i‖ + |X i-D i|) * e i := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he'
    rw [sq_abs] at hh
    nlinarith [mul_nonneg a.1 b.1, pow_le_pow_left₀ b.1 b.2 2]
  have hsum := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hsum
  unfold energy
  change (∑ i ∈ range M, e i) ≤ δ at ha
  linarith

/-- The error after differencing is small even at points where the
centering correction itself has large modulus. -/
theorem Fits.round {u : ℕ → ℂ} (h : Fits M p δ u) (hM : 0 < M)
    (hδ : δ < 1/20) (hp : 0 < p) (hpd : p ≤ δ) (hmp : M*p^2 ≤ δ) :
    ∃ b < M, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(1-z) * (z^b - poly M u z)‖^2 ≤ 20*(1+5*δ-energy M u) := by
  obtain ⟨R,t,hR,ht,ht' ,ha⟩ := h
  let X := fun i ↦ t*(R i - R (i+1))
  let D := fun i ↦ t*p*R i
  let E := fun i ↦ u i - ((X i - D i : ℝ) : ℂ)
  let v := ∑ i ∈ range M, X i^2
  have hx (i) (hi : i < M) : 0 ≤ X i ∧ X i ≤ 1 := by
    have h0 := sub_nonneg.mpr (hR.2.2 i hi)
    exact ⟨mul_nonneg ht h0,(mul_le_of_le_one_left h0 ht').trans
      ((sub_le_self _ (hR.2.1 (i+1)).1).trans (hR.2.1 i).2)⟩
  have hs : (∑ i ∈ range M, X i) ≤ 1 := by
    unfold X
    rw [← mul_sum,sum_range_sub',hR.1]
    exact (mul_le_of_le_one_right ht (by linarith [(hR.2.1 M).1])).trans ht'
  have hd (i) : 0 ≤ D i ∧ D i ≤ p := by
    exact ⟨mul_nonneg (mul_nonneg ht hp.le) (hR.2.1 i).1,
      (mul_le_of_le_one_right (mul_nonneg ht hp.le) (hR.2.1 i).2).trans
        (mul_le_of_le_one_left hp.le ht')⟩
  have he (i) : t * centered p R i = X i - D i := by unfold centered X D; ring
  simp_rw [he] at ha
  have hcost : energy M u ≤ v + 4*δ := energy_cost hδ hp hpd hmp X D hx hd ha
  obtain ⟨b,hb,hb'⟩ := round_mass hM X (fun i hi ↦ (hx i hi).1) hs
  refine ⟨b,hb,?_⟩
  intro z hz
  let P := poly M (fun i ↦ (X i : ℂ)) z
  let Q := poly M (fun i ↦ (D i : ℂ)) z
  have hw : ‖1-z‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_sub_le (1:ℂ) z
  have hx' : ‖z^b - P‖ ≤ 2*(1-v) := by
    rw [← poly_single hb]
    unfold P
    rw [poly_sub]
    exact (poly_le _ hz).trans hb'
  have hD : ‖(1-z)*Q‖ ≤ 2*δ :=
    (poly_monotone D (fun i ↦ (hd i).1)
      (fun i hi ↦ mul_le_mul_of_nonneg_left (hR.2.2 i hi) (mul_nonneg ht hp.le)) hz).trans
        (by linarith [(hd 0).2])
  have hE : ‖poly M E z‖ ≤ δ := (poly_le _ hz).trans ha
  have hu : poly M u z = (P-Q)+poly M E z := by
    unfold P Q E
    rw [poly_sub]
    simp only [poly,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  have hh : ‖(1-z) * (z^b - poly M u z)‖ ≤ 4*(1-v)+4*δ := by
    have heq : (1-z) * (z^b - poly M u z) =
        ((1-z)*(z^b-P) + (1-z)*Q) - (1-z)*poly M E z := by rw [hu]; ring
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul (1-z) (z^b-P),norm_mul (1-z) (poly M E z)]
    nlinarith [mul_le_mul hw hx' (norm_nonneg _) (by norm_num),
      mul_le_mul hw hE (norm_nonneg _) (by norm_num)]
  have hv : 0 ≤ v := sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hle : ‖(1-z) * (z^b - poly M u z)‖ ≤ 5 := by linarith
  nlinarith only [hh,hcost,mul_le_mul_of_nonneg_right hle
    (norm_nonneg ((1-z) * (z^b - poly M u z)))]

end RankOne

end
end

/-! ## RankOne.Modulate -/

/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/

/-!
# One perturbation for all labels

Translate the input to every labeled polynomial by the same point of
the torus. A common nonnegative cutoff preserves the simultaneous
approximation by centered mass drops. The structure LabelData records
the extra frequency and curvature estimates required for sampling.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

universe uJ
def liftX {J : Type uJ} (z : J → UnitAddCircle) (j : J) : ℝ :=
  AddCircle.equivIoc 1 (-1/2) (z j)

def weight {J : Type uJ} [Fintype J] (g : ℝ → ℝ) (z : J → UnitAddCircle) : ℝ :=
  ∏ j, g (liftX z j)

/-- The same torus argument is used for every label. -/
def modulatedPoint {n : ℕ} {J : Type uJ} [Fintype J] (b : J → Fin n → ℝ)
    (B : ℝ) (y : Tor n) (z : J → UnitAddCircle) : Tor n :=
  y + fun k ↦ ((B/2*∑ j, b j k*liftX z j^2 : ℝ) : UnitAddCircle)

lemma modulated_value {n : ℕ} {J : Type uJ} [Fintype J]
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (f : Tor n → ℝ) (hc : ∀ y : Fin n → UnitAddCircle,
      (f y : ℂ) = (∑ s ∈ S, c s*mFourier s y)+
        conj (∑ s ∈ S, c s*mFourier s y))
    (g : ℝ → ℝ) (hg : ∀ x, 0≤g x ∧ g x≤1)
    (b : J → Fin n → ℝ) (B : ℝ) (y : Fin n → UnitAddCircle)
    (z : J → UnitAddCircle) :
    (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) +
      conj (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) =
        (↑(weight g z * f (modulatedPoint b B y z)) : ℂ) := by
  let x : J → ℝ := fun j ↦ AddCircle.equivIoc 1 (-1/2) (z j)
  let u : Fin n → UnitAddCircle := fun k ↦ ((B/2*∑ j, b j k*x j^2 : ℝ) : UnitAddCircle)
  let A : ℝ := ∏ j, g (x j)
  have hA0 : 0≤A := Finset.prod_nonneg (fun j _ ↦ (hg _).1)
  have hA1 : A≤1 := Finset.prod_le_one₀ (fun j _ ↦ (hg _).1) (fun j _ ↦ (hg _).2)
  have he : (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) = (A : ℂ)*∑ s∈S, c s*mFourier s (y+u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hp : (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)) =
        (A : ℂ)*mFourier s u := by
      change (∏ j, (g (x j) : ℂ)*phase (B*rowForm s (b j)) 0 (x j)) = _
      rw [Finset.prod_mul_distrib,phase_tensor_character]
      simp only [A,Complex.ofReal_prod,u]
    rw [hp,mFourier_add_point]
    ring
  rw [he,map_mul,conj_ofReal,← mul_add,← hc]
  rw [Complex.ofReal_mul]
  rfl

lemma spread_trunc_close {n : ℕ} {J : Type uJ} [Fintype J] [DecidableEq J]
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (f : Tor n → ℝ) (hc : ∀ y : Fin n → UnitAddCircle,
      (f y : ℂ) = (∑ s∈S, c s*mFourier s y)+conj (∑ s∈S, c s*mFourier s y))
    {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg : ∀ x, 0≤g x ∧ g x≤1) {α : ℝ} (hα0 : 0≤α) (hα : α<1/2)
    (hga : tsupport g ⊆ Set.Icc (-α) α)
    (b : J → Fin n → ℝ) (hb : ∀ s∈S, ∀ j, rowForm s (b j)≠0)
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ B : ℝ in atTop, ∀ y : Fin n → UnitAddCircle, ∀ z : J → UnitAddCircle,
      ‖(∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j))+
        conj (∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j)) -
        (↑(weight g z * f (modulatedPoint b B y z)) : ℂ)‖ ≤ δ := by
  classical
  have hsupp : tsupport (fun x ↦ (g x : ℂ)) = tsupport g := by
    unfold tsupport
    apply congrArg closure
    ext x
    change ((g x : ℂ)≠0) ↔ g x≠0
    exact Complex.ofReal_ne_zero
  have hgc' : HasCompactSupport (fun x ↦ (g x : ℂ)) := by simpa only [HasCompactSupport,hsupp] using hgc
  have hgs' : ContDiff ℝ ∞ (fun x ↦ (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hgs
  have hg' : ∀ x, ‖(g x : ℂ)‖≤1 := by intro x; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg x).1] using (hg x).2
  have hga' : tsupport (fun x ↦ (g x : ℂ)) ⊆ Set.Icc (-α) α := by
    simpa only [hsupp] using hga
  have hh (s : S) : ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 1≤B → ∀ z : J → UnitAddCircle,
      ‖(∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s.val (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s.val (b j)) (z j))‖≤C/B :=
    tensor_uniform_error hgc' hgs' hg' hα0 hα hga' (hb s.val s.property)
  choose C hC hE using hh
  let A : ℝ := ∑ s : S, ‖c s.val‖*C s
  have hlim : Tendsto (fun B : ℝ ↦ 2*A/B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hlim.eventually (eventually_lt_nhds hδ),eventually_ge_atTop (1:ℝ)] with B hBδ hB
  intro y z
  let T : ℂ := ∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j)
  let G : ℂ := ∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)
  have hTG : ‖T-G‖≤A/B := by
    dsimp [T,G]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ s∈S, ‖c s*mFourier s y*((∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)))‖ := by
          simp only [mul_sub]; exact norm_sum_le _ _
      _ = ∑ s : S, ‖c s.val‖*‖(∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s.val (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s.val (b j)) (z j))‖ := by
          simp only [norm_mul,mFourier_norm_apply,mul_one]
          exact (Finset.sum_attach _ _).symm
      _ ≤ ∑ s : S, ‖c s.val‖*(C s/B) := Finset.sum_le_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hE s B hB z) (norm_nonneg _))
      _ = A/B := by simp only [A,mul_div_assoc,Finset.sum_div]
  have hm := modulated_value S c f hc g hg b B y z
  change G+conj G = _ at hm
  rw [← hm]
  change ‖(T+conj T)-(G+conj G)‖ ≤ δ
  calc
    _ = ‖(T-G)+conj (T-G)‖ := by congr 1; simp only [map_sub]; ring
    _ ≤ ‖T-G‖+‖conj (T-G)‖ := norm_add_le _ _
    _ ≤ 2*A/B := by rw [norm_conj, mul_div_assoc]; linarith
    _ ≤ δ := hBδ.le

structure LabelData (M : ℕ) (p : ℝ) (I J : Type) [Fintype I] [Fintype J] (δ : ℝ) where
  frequency : I → J → ℤ
  coefficient : I → ℂ
  velocity : J → ℝ
  nonzero : ∀ i, frequency i ≠ 0
  nonparallel : ∀ i i', i≠i' → ∀ t : ℝ,
    ¬∀ j, (frequency i j : ℝ)=t*(frequency i' j : ℝ)
  label : I → ℕ
  label_lt : ∀ i, label i < M
  fit : ∀ y : J → UnitAddCircle, Fits M p δ (fun l ↦
    (∑ i, select label coefficient l i*mFourier (frequency i) y)+
      conj (∑ i, select label coefficient l i*mFourier (frequency i) y))
  energy : (1-3*δ)^2 ≤ 2*∑ i, ‖coefficient i‖^2
  curvature : ∀ i, (∑ j, (frequency i j : ℝ)*velocity j)≠0
  width : 2*∑ i, |∑ j, (frequency i j : ℝ)*velocity j| < 1
  size : ∀ i, ‖coefficient i‖^2 ≤ ((1+δ)^3/(1-δ))*
    |∑ j, (frequency i j : ℝ)*velocity j|

structure LabelPacket (M : ℕ) (p δ : ℝ) where
  I : Type
  J : Type
  fintypeI : Fintype I
  fintypeJ : Fintype J
  nonemptyI : Nonempty I
  data : @LabelData M p I J fintypeI fintypeJ δ

attribute [instance] LabelPacket.fintypeI LabelPacket.fintypeJ LabelPacket.nonemptyI

end RankOne

end
end

/-! ## RankOne.Spread -/

/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/

/-!
# Spreading a labeled family of Fourier coefficients

Apply the quadratic spreading estimates to all positive frequencies at
once. Keep the original label on each new frequency. Truncating the
common modulation costs a prescribed error in the sum over labels, the
quantity needed for rounding.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

universe uJ
theorem spread {M : ℕ} {p : ℝ} (D : Scheme p M) (hM : 0 < M) {δ : ℝ} (hδ : 0<δ) (hδ20 : δ<1/20)
    (he : 1-δ ≤ D.E) (he' : D.E ≤ 1) :
    Nonempty (LabelPacket M p δ) := by
  classical
  have hδ1 : δ<1 := by linarith
  have hd : 0<1+δ := by linarith
  let n := D.n
  obtain ⟨S,c,hSn,hS,hc,hpoly,htag,heq⟩ := Half.data D (by linarith)
  have hElo := he.trans_eq heq.symm
  have hEhi := heq.trans_le he'
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  let I := ↥S
  have : Nonempty I := ⟨⟨hSn.choose,hSn.choose_spec⟩⟩
  let f : I → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i ↦ rowForm i.val
  have hf (i : I) : f i≠0 := positive_rowForm_ne_zero (hS i.val i.property)
  have hfp (i j : I) (hij : i≠j) (t : ℝ) : f i≠t • f j :=
    positive_rowForm_nonparallel (hS i.val i.property) (hS j.val j.property)
      (fun h ↦ hij (Subtype.ext h)) t
  obtain ⟨γ,hγ⟩ := Curvature.exists_generic f hf
  let ρ : I → ℝ := fun i ↦ |f i γ|
  have hρ (i : I) : 0<ρ i := abs_pos.mpr (hγ i)
  have hc0 (i : I) : 0<‖c i.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hc i.val i.property))
  obtain ⟨τ,hτ,b,hb,hdet⟩ := Curvature.determinant_tuning f hf hfp
    (fun i ↦ ‖c i.val‖^2/ρ i) (fun i ↦ div_pos (hc0 i) (hρ i)) hδ hδ1
  let β : I → I → ℝ := fun i j ↦ f i (b j)
  have hβ (i j : I) : β i j≠0 := hb i j
  obtain ⟨g,hgs,hgc,⟨α,hα0,hα,hga⟩,hg,hgm⟩ := cutoff_power (D := Fintype.card I) hδ hδ1
  let g' : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hgs' : ContDiff ℝ ∞ g' := Complex.ofRealCLM.contDiff.comp hgs
  have hgc' : HasCompactSupport g' := hgc.comp_left (g := (Complex.ofReal : ℝ → ℂ)) (by simp)
  have hg' : ∀ x, ‖g' x‖≤1 := by
    intro x
    simpa [g',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg x).1] using (hg x).2
  have hga' : tsupport g' ⊆ Set.Icc (-α) α :=
    (tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) (by simp) g).trans hga
  have hm' : 1-δ < (∫ x : ℝ, ‖g' x‖^2)^(Fintype.card I) := by
    simpa only [g',Complex.norm_real,Real.norm_eq_abs,sq_abs] using hgm
  have hcards : ∀ᶠ B : ℝ in atTop, ∀ i : I,
      ((multiBox B (β i)).card : ℝ)≤(1+δ)*B^(Fintype.card I)*determinant (β i) := by
    rw [Filter.eventually_all]
    exact fun i ↦ multiBox_eventual_card (hβ i) hδ
  have hε : 0<(1+δ)^2-1 := by nlinarith
  have hcoeffs : ∀ᶠ B : ℝ in atTop, ∀ i : I, ∀ u : I → ℤ,
      B^(Fintype.card I)*determinant (β i)*
        ‖∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)‖^2 ≤ (1+δ)^2 := by
    rw [Filter.eventually_all]
    intro i
    simpa only [add_sub_cancel] using tensor_coefficient_eventual hgc' hgs' hg' (hβ i) hε
  have hmasses : ∀ᶠ B : ℝ in atTop, ∀ i : I,
      1-2*δ ≤ ∑ u∈multiBox B (β i), ‖∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)‖^2 := by
    rw [Filter.eventually_all]
    intro i
    exact ((tensor_mass_tendsto hgc' hgs' hg' hα0.le hα hga' (hβ i)).eventually
      (eventually_gt_nhds (by linarith : 1-2*δ<(∫ x : ℝ, ‖g' x‖^2)^(Fintype.card I)))).mono (fun _ h ↦ h.le)
  let F := fun (l : Fin M) (B : ℝ) (y : Tor n) (z : I → UnitAddCircle) ↦
    ∑ s∈S, select D.tag c l.val s * mFourier s y *
      ∏ j, rowTrunc g' B (rowForm s (b j)) (z j)
  have hbound : ∀ᶠ B : ℝ in atTop, ∀ l : Fin M, ∀ y z,
      ‖F l B y z + conj (F l B y z) -
        (↑(weight g z * coeff p D.R l.val (modulatedPoint b B y z)) : ℂ)‖ ≤ δ/M := by
    rw [Filter.eventually_all]
    intro l
    exact spread_trunc_close S (select D.tag c l.val) (coeff p D.R l.val) (hpoly _ l.isLt)
      hgs hgc hg hα0.le hα hga b (by intro s hs j; exact hb ⟨s,hs⟩ j) (div_pos hδ hMr)
  obtain ⟨B,hBc,hBs,hBm,hBd,hB⟩ :=
    (hcards.and (hcoeffs.and (hmasses.and (hbound.and (eventually_ge_atTop (1:ℝ)))))).exists
  have hB0 : 0<B := lt_of_lt_of_le zero_lt_one hB
  let U (i : I) := multiBox B (β i)
  let Q := (i : I) × ↥(U i)
  let J := Fin n ⊕ I
  let A : Q → J → ℤ := fun q ↦ Sum.elim q.1.val q.2.val
  let T (i : I) (u : I → ℤ) : ℂ := ∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)
  let C : Q → ℂ := fun q ↦ c q.1.val*T q.1 q.2.val/(1+δ : ℂ)
  let P : ℝ := B^(Fintype.card I)
  have hP : 0<P := pow_pos hB0 _
  let den : ℝ := τ*P*(1+δ)^3
  have hden : 0<den := by dsimp [den]; positivity
  let v : J → ℝ := Sum.elim (fun k ↦ γ k/den) (fun _ ↦ 0)
  have hcurv (q : Q) : (∑ j, (A q j : ℝ)*v j)=f q.1 γ/den := by
    simp only [J,A,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,
      Finset.sum_const_zero,add_zero,← mul_div_assoc,← Finset.sum_div]
    simp only [f,rowForm_apply]
  have hwidth (q : Q) : |∑ j, (A q j : ℝ)*v j|=ρ q.1/den := by
    rw [hcurv,abs_div,abs_of_pos hden]
  have hC (q : Q) : ‖C q‖^2=‖c q.1.val‖^2*‖T q.1 q.2.val‖^2/(1+δ)^2 := by
    dsimp [C]
    rw [norm_div,norm_mul,div_pow,mul_pow]
    norm_cast
    rw [Real.norm_eq_abs,abs_of_pos hd]
  have hsum : (∑ q : Q, ‖C q‖^2)=
      (∑ i : I, ‖c i.val‖^2*(∑ u∈U i, ‖T i u‖^2))/(1+δ)^2 := by
    simp only [Q,Fintype.sum_sigma,hC]
    simp only [← Finset.sum_div,← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (Finset.sum_subtype (U i) (fun _ ↦ Iff.rfl) (fun u ↦ ‖T i u‖^2)).symm
  have hElo' : 1-δ≤2*∑ i : I, ‖c i.val‖^2 := by
    simpa only [← Finset.sum_coe_sort S] using hElo
  have hEhi' : 2*∑ i : I, ‖c i.val‖^2≤1 := by
    simpa only [← Finset.sum_coe_sort S] using hEhi
  have helo : (1-3*δ)^2≤2*∑ q : Q, ‖C q‖^2 := by
    have h2 : 0≤1-2*δ := by linarith
    have hterm : (∑ i : I, ‖c i.val‖^2)*(1-2*δ)≤∑ i : I, ‖c i.val‖^2*(∑ u∈U i, ‖T i u‖^2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hBm i) (sq_nonneg _)
    have he := mul_le_mul_of_nonneg_right hElo' h2
    rw [hsum]
    apply (spread_numeric_energy hδ hδ20).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hterm,he]) (sq_nonneg _)
  have hwterm (i : I) : ((U i).card : ℝ)*(ρ i/den)≤‖c i.val‖^2/(1+δ) := by
    apply spread_numeric_width hδ hτ hP (hρ i)
    · simpa only [determinant,β,mul_div_assoc] using (hdet i).2
    · exact hBc i
  have hwsum : 2*(∑ q : Q, |∑ j, (A q j : ℝ)*v j|)≤1/(1+δ) := by
    simp only [hwidth,Q,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_coe]
    calc
      _ ≤ 2*(∑ i : I, ‖c i.val‖^2/(1+δ)) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hwterm i)) (by norm_num)
      _ = (2*∑ i : I, ‖c i.val‖^2)/(1+δ) := by rw [← Finset.sum_div]; ring
      _ ≤ 1/(1+δ) := div_le_div_of_nonneg_right hEhi' hd.le
  let L : Q → ℕ := fun q ↦ D.tag q.1.val
  have hfit (y : J → UnitAddCircle) :
      Fits M p δ (fun l ↦ (∑ q : Q, select L C l q*mFourier (A q) y)+
        conj (∑ q : Q, select L C l q*mFourier (A q) y)) := by
    let z : I → UnitAddCircle := y ∘ Sum.inr
    let x : Tor n := modulatedPoint b B (y ∘ Sum.inl) z
    have h0 : 0 ≤ weight g z := Finset.prod_nonneg (fun j _ ↦ (hg _).1)
    have h1 : weight g z ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hg _).1) (fun j _ ↦ (hg _).2)
    refine ⟨fun i ↦ D.R i x, weight g z/(1+δ), D.dec x, div_nonneg h0 hd.le,
      (div_le_one hd).mpr (by linarith),?_⟩
    apply le_trans (b := ∑ _i ∈ Finset.range M, δ/(M:ℝ))
    swap
    · simp only [sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    apply sum_le_sum
    intro k hk
    let l : Fin M := ⟨k,mem_range.mp hk⟩
    let Z := F l B (y ∘ Sum.inl) z
    have he : (∑ q : Q, select L C l.val q*mFourier (A q) y)=Z/(1+δ : ℂ) := by
      rw [Fintype.sum_sigma]
      have hi (i : I) : (∑ u : U i, select L C l.val ⟨i,u⟩*mFourier (A ⟨i,u⟩) y)=
          (select D.tag c l.val i.val*mFourier i.val (y ∘ Sum.inl)*(∏ j : I, rowTrunc g' B (β i j) (y (Sum.inr j))))/(1+δ : ℂ) := by
        rw [tensor_trunc_expand]
        have hx (u : U i) : select L C l.val ⟨i,u⟩ =
            select D.tag c l.val i.val*T i u.val/(1+δ : ℂ) := by
          simp only [select,L,C]
          split <;> simp
        simp_rw [hx]
        change (∑ u : U i, (select D.tag c l.val i.val*T i u.val/(1+δ : ℂ))*mFourier (Sum.elim i.val u.val) y)=_
        simp only [mFourier_sum_type,Finset.mul_sum,Finset.sum_div]
        rw [← Finset.sum_coe_sort (U i)]
        apply Finset.sum_congr rfl
        intro u _
        dsimp [T, Function.comp_def]
        ring
      simp_rw [hi]
      rw [← Finset.sum_div]
      congr 1
      simpa only [Z,F,z,β,f,Function.comp_apply] using Finset.sum_coe_sort S
        (fun s ↦ select D.tag c l.val s*mFourier s (y ∘ Sum.inl)*∏ j : I, rowTrunc g' B (rowForm s (b j)) (y (Sum.inr j)))
    change ‖(∑ q : Q, select L C l.val q*mFourier (A q) y)+
      conj (∑ q : Q, select L C l.val q*mFourier (A q) y) -
      (↑(weight g z/(1+δ) * coeff p D.R l.val x) : ℂ)‖ ≤ δ/M
    have hq : (↑(weight g z/(1+δ) * coeff p D.R l.val x) : ℂ) =
        (↑(weight g z * coeff p D.R l.val x) : ℂ)/(1+δ:ℂ) := by push_cast; ring
    rw [he,map_div₀,map_add,map_one,conj_ofReal,← add_div,hq,← sub_div,norm_div]
    have he' : ‖(1:ℂ)+(δ:ℂ)‖=1+δ := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    rw [he']
    exact (div_le_self (norm_nonneg _) (by linarith : 1≤1+δ)).trans (hBd l (y ∘ Sum.inl) z)
  have hQ : Nonempty Q := by
    let i : I := Classical.choice inferInstance
    have hu : (0 : I → ℤ)∈U i := by
      simp only [U,multiBox,Fintype.mem_piFinset,Pi.zero_apply,mem_box,Int.cast_zero,abs_zero]
      intro j
      positivity
    exact ⟨⟨i,⟨0,hu⟩⟩⟩
  refine ⟨⟨Q,J,inferInstance,inferInstance,hQ,⟨A,C,v,?_,?_,L,(fun q ↦ htag _ q.1.property),hfit,helo,?_,?_,?_⟩⟩⟩
  · intro q hz
    apply primitive_ne_zero (positive_primitive (hS q.1.val q.1.property))
    funext k
    exact congrFun hz (Sum.inl k)
  · rintro ⟨s,u⟩ ⟨t,w⟩ hne a ha
    have hh := positive_parallel_eq (hS s.val s.property) (hS t.val t.property)
      (fun k ↦ ha (Sum.inl k))
    have hst : s=t := Subtype.ext hh.1
    subst t
    have huw : u=w := by
      apply Subtype.ext
      funext j
      have hj := ha (Sum.inr j)
      change (u.val j : ℝ)=a*(w.val j : ℝ) at hj
      rw [hh.2,one_mul] at hj
      exact_mod_cast hj
    exact hne (by rw [huw])
  · intro q
    rw [hcurv]
    exact div_ne_zero (hγ q.1) hden.ne'
  · apply hwsum.trans_lt
    exact (div_lt_one hd).mpr (by linarith)
  · intro q
    rw [hC,hwidth]
    apply spread_numeric_coefficient hδ hδ1 hτ hP (hρ q.1) (sq_nonneg _) (sq_nonneg _)
    · simpa only [determinant,β,mul_div_assoc] using (hdet q.1).1
    · exact hBs q.1 q.2.val

end RankOne

end
end

/-! ## RankOne.Modes -/

/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/

/-!
# A sampling bound uniform in the offset variable

Each frequency pair contributes to just one label. On evaluation, its
two terms acquire the same factor z raised to that label. The proof of
mode_uniform allows the coefficients to change as long as their
absolute values stay fixed. This gives one estimate for every z.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail UnitAddTorus Packing Cutoff Sampling

universe uP

theorem mode_uniform {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c₀ : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1) (hlam : ∀ i, lam i≠0)
    {K : ℝ} (hK : 0≤K) (hc : ∀ i, ‖c₀ i‖/Real.sqrt |lam i|≤K)
    (hsparse : ∀ t : ℝ, ∀ i j : P, ∀ l m : ℤ,
      g i (((l : ℝ)-(b i+t))/lam i)≠0 → g j (((m : ℝ)-(b j+t))/lam j)≠0 →
      i=j ∧ l=m) :
    ∃ C : ℝ, 0≤C ∧ ∀ c : P → ℂ, (∀ i, ‖c i‖ = ‖c₀ i‖) → ∀ N : ℕ, 1≤N → ∀ t∈Set.Icc (0:ℝ) 1,
      ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N,
        modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)‖≤K+C/N := by
  classical
  have hh (i : P) := uniform_poisson_chirp (hgc i) (hgs i)
    (A := 1) (B := |b i|+1) (by norm_num) (by positivity)
    (fun x hx ↦ by have := hgi i hx; constructor <;> linarith [this.1,this.2]) (hlam i)
  choose J C hC hest using hh
  let D := ∑ i, ‖c₀ i‖*C i
  have hD : 0≤D := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (hC i))
  refine ⟨D,hD,?_⟩
  intro c hcn N hN t ht
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<N := by omega
  have hb (i : P) : |b i+t|≤|b i|+1 :=
    (abs_add_le _ _).trans (add_le_add_right (show |t|≤1 by rw [abs_of_nonneg ht.1]; exact ht.2) _)
  let W (i : P) (l : ℤ) := (c i*realPhase (2*Real.pi*N*d i))*stationaryWave (g i) N (lam i) (b i+t) l
  let S : Finset (P × ℤ) := Finset.univ.sigma J |>.map
    ⟨fun p ↦ (p.1,p.2),by intro x y h; exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hlead : ‖∑ i, ∑ l∈J i, W i l‖≤K := by
    have he : (∑ i, ∑ l∈J i, W i l)=∑ p∈S, W p.1 p.2 := by
      simp only [S,Finset.sum_map,Finset.sum_sigma]
      rfl
    rw [he]
    apply norm_sum_sparse S (fun p ↦ W p.1 p.2) hK
    · intro p _
      simp only [W,norm_mul,norm_realPhase,mul_one,stationaryWave_norm]
      calc
        _ ≤ ‖c p.1‖*(1/Real.sqrt |lam p.1|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hgb _ _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ ≤ K := by simpa only [mul_one_div] using (show ‖c p.1‖/Real.sqrt |lam p.1|≤K by rw [hcn]; exact hc p.1)
    · intro p _ q _ hp hq
      have hgp : g p.1 (((p.2 : ℝ)-(b p.1+t))/lam p.1)≠0 := by
        intro hz; apply hp; simp [W,stationaryWave,hz]
      have hgq : g q.1 (((q.2 : ℝ)-(b q.1+t))/lam q.1)≠0 := by
        intro hz; apply hq; simp [W,stationaryWave,hz]
      exact Prod.ext (hsparse t _ _ _ _ hgp hgq).1 (hsparse t _ _ _ _ hgp hgq).2
  let A (i : P) := (1/(Real.sqrt N : ℂ))*∑ k : Fin N,
    g i ((k : ℝ)/N)*phase (lam i/N) (-(b i+t)) k
  have hA (i : P) : ‖A i-∑ l∈J i, stationaryWave (g i) N (lam i) (b i+t) l‖≤C i/N := by
    have h := (hest i (N : ℝ) (b i+t) hNr (hb i)).2
    rw [tsum_eq_sum_fin _ (fun k hk ↦ by rw [sampled_support_zero (hgi i) hN0 hk,zero_mul])] at h
    simpa only [Int.cast_natCast] using h
  have herr : ‖(∑ i, (c i*realPhase (2*Real.pi*N*d i))*A i)-
      ∑ i, ∑ l∈J i, W i l‖≤D/N := by
    simp only [W,← Finset.mul_sum,← Finset.sum_sub_distrib,← mul_sub]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, ‖c i‖*(C i/N) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_mul,norm_realPhase,mul_one] using
          mul_le_mul_of_nonneg_left (hA i) (norm_nonneg (c i))
      _ = D/N := by simp only [D,hcn,Finset.sum_div,mul_div_assoc]
  have he : (1/(Real.sqrt N : ℂ))*∑ k : Fin N,
      modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)=
      ∑ i, (c i*realPhase (2*Real.pi*N*d i))*A i := by
    rw [mode_modulate,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A]
    ring
  rw [he]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add herr hlead).trans_eq (add_comm _ _))

variable {M : ℕ} {p δ : ℝ}

lemma Fits.shrink {u : ℕ → ℂ} (h : Fits M p δ u) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Fits M p δ (fun l ↦ (a : ℂ) * u l) := by
  obtain ⟨R,t,hr,ht,ht',he⟩ := h
  refine ⟨R,a*t,hr,mul_nonneg ha ht,(mul_le_of_le_one_left ht ha').trans ht',?_⟩
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc,Complex.ofReal_mul,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_of_le_one_left (norm_nonneg _) ha'

lemma fits_sum {H : ℕ} (hH : 1 ≤ H) (χ : Fin H → ℝ) (F : Fin H → ℕ → ℂ)
    (hχ : ∀ h, 0≤χ h ∧ χ h≤1) (hF : ∀ h, Fits M p δ (F h))
    (hdisj : ∀ i j, i≠j → χ i*χ j=0) :
    Fits M p δ (fun l ↦ ∑ h, (χ h : ℂ)*F h l) := by
  classical
  obtain ⟨h,hh⟩ : ∃ h, ∀ i, i ≠ h → χ i = 0 := by
    by_cases hn : ∃ h, χ h≠0
    · obtain ⟨h,hh⟩ := hn
      exact ⟨h,fun i hi ↦ (mul_eq_zero.mp (hdisj i h hi)).resolve_right hh⟩
    · push Not at hn
      exact ⟨⟨0,hH⟩,fun i _ ↦ hn i⟩
  have he (l) : (∑ h, (χ h : ℂ)*F h l) = (χ h : ℂ) * F h l :=
    Finset.sum_eq_single h (fun i _ hi ↦ by simp [hh i hi]) (by simp)
  simp_rw [he]
  exact (hF h).shrink (hχ h).1 (hχ h).2

variable {P : Type} [Fintype P]

omit [Fintype P] in
lemma select_energy (a : P → ℕ) (ha : ∀ i, a i < M) (c : P → ℂ) (i : P) :
    ∑ l ∈ Finset.range M, ‖select a c l i‖^2 = ‖c i‖^2 := by
  rw [Finset.sum_eq_single (a i)]
  · simp [select]
  · intro j _ hj; simp [select,Ne.symm hj]
  · simp [ha i]

lemma labels_energy (a : P → ℕ) (ha : ∀ i, a i < M) (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1)
    (hfreq : ∀ i j, i≠j → (lam i≠lam j ∨ ∀ l : ℤ, (l : ℝ)≠b i-b j) ∨
      ∀ x, g i x*conj (g j x)=0) :
    Tendsto (fun N : ℕ ↦ (∑ k : Fin N,
      energy M (fun l ↦ modeSum g (select a c l) lam b d N k))/(N : ℝ))
      atTop (𝓝 (∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2))) := by
  have h := tendsto_finsetSum (Finset.range M) fun l _ ↦
    mode_energy g (select a c l) lam b d hgc hgs hgi hgb hfreq
  have he : (∑ l ∈ Finset.range M, ∑ i, ‖select a c l i‖^2*(∫ x : ℝ, ‖g i x‖^2)) =
      ∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,select_energy a ha]
  rw [he] at h
  apply h.congr'
  filter_upwards [] with N
  simp only [energy, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma mode_poly (a : P → ℕ) (ha : ∀ i, a i < M) (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (k : Fin N) (z : ℂ) :
    poly M (fun l ↦ modeSum g (select a c l) lam b d N k) z =
      modeSum g (fun i ↦ c i*z^(a i)) lam b d N k := by
  classical
  simp only [poly,modeSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (a i)]
  · simp only [select,ite_true]
    ring
  · intro l _ hl
    simp [select,Ne.symm hl]
  · simp [ha i]

end RankOne

end
end

/-! ## RankOne.Sample -/

/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/

/-!
# From packed frequencies to columns

The signed interval packing ensures that at most one stationary
contribution matters at a time. Sampling the quadratic phases gives
a uniform maximum estimate in the two circle variables. A separate
mean-square argument supplies the energy needed to round the columns.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail UnitAddTorus Packing Cutoff Sampling

theorem sample_labels {M : ℕ} {p δ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℤ) (c : I → ℂ) (v : J → ℝ) {H : ℕ} (hH : 1≤H)
    (θ : Fin H → J → ℝ)
    (label : I → ℕ) (hlab : ∀ i, label i < M)
    (hfit : ∀ y : J → UnitAddCircle, Fits M p δ (fun l ↦ ∑ i, select label c l i*mFourier (a i) y))
    (hlam : ∀ i, (∑ j, (a i j : ℝ)*v j)≠0)
    (hwidth : ∀ i, |∑ j, (a i j : ℝ)*v j|/(H : ℝ)<1)
    (hpack : ∀ h h' : Fin H, ∀ i i' : I, (h,i)≠(h',i') →
      Disjoint (circleInterval (((∑ j, (a i j : ℝ)*θ h j : ℝ)) : UnitAddCircle)
        (|∑ j, (a i j : ℝ)*v j|/H))
      (circleInterval (((∑ j, (a i' j : ℝ)*θ h' j : ℝ)) : UnitAddCircle)
        (|∑ j, (a i' j : ℝ)*v j|/H)))
    {K : ℝ} (hK : 0≤K) (hδ : 0<δ)
    (hc : ∀ i, ‖c i‖/Real.sqrt |∑ j, (a i j : ℝ)*v j|≤K) :
    ∃ X : (N : ℕ) → Fin N → ℕ → ℂ, ∃ L C : ℝ,
      0≤C ∧ (1-δ)*(∑ i, ‖c i‖^2)≤L ∧
      (∀ N : ℕ, 1≤N → ∀ k, Fits M p δ (X N k)) ∧
      Tendsto (fun N : ℕ ↦ (∑ k : Fin N, energy M (X N k))/(N : ℝ)) atTop (𝓝 L) ∧
      ∀ N : ℕ, 1≤N → ∀ z : ℂ, ‖z‖ = 1 → ∀ t∈Set.Icc (0:ℝ) 1,
        ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N, (poly M (X N k) z)*realPhase (2*Real.pi*t*k)‖≤K+C/N := by
  classical
  obtain ⟨χ,hχs,hχc,hχi,hχb,hχm⟩ := block_cutoffs hH hδ
  let lam₀ (i : I) := ∑ j, (a i j : ℝ)*v j
  let α (p : Fin H × I) := ∑ j, (a p.2 j : ℝ)*θ p.1 j
  let xstar (h : Fin H) := ((h : ℝ)+1/2)/H
  let lam (p : Fin H × I) := lam₀ p.2
  let b (p : Fin H × I) := α p-lam p*xstar p.1
  let d (p : Fin H × I) := lam p*(xstar p.1)^2/2
  let g (p : Fin H × I) (x : ℝ) : ℂ := (χ p.1 x : ℂ)
  let cp (p : Fin H × I) := c p.2
  let lp (p : Fin H × I) := label p.2
  have hlp (p : Fin H × I) : lp p < M := hlab p.2
  have hgc (p : Fin H × I) : HasCompactSupport (g p) :=
    (hχc p.1).comp_left (show Complex.ofReal 0=0 by simp)
  have hgs (p : Fin H × I) : ContDiff ℝ ∞ (g p) :=
    Complex.ofRealCLM.contDiff.comp (hχs p.1)
  have hgb (p : Fin H × I) (x : ℝ) : ‖g p x‖≤1 := by
    simpa only [g,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hχb p.1 x).1] using (hχb p.1 x).2
  have hgis (p : Fin H × I) : tsupport (g p)⊆Set.Ioo ((p.1 : ℝ)/H) (((p.1 : ℝ)+1)/H) :=
    (tsupport_comp_subset (show Complex.ofReal 0=0 by simp) (χ p.1)).trans (hχi p.1)
  have hgi (p : Fin H × I) : tsupport (g p)⊆Set.Ioo (0:ℝ) 1 := by
    apply (tsupport_comp_subset (show Complex.ofReal 0=0 by simp) (χ p.1)).trans
    exact block_support_unit hH p.1 (hχi p.1)
  have hsparse := stationary_unique hH Prod.fst g α lam (fun p ↦ hlam p.2)
    (fun p ↦ hwidth p.2) hgis (fun p q hpq ↦ hpack p.1 q.1 p.2 q.2 hpq)
  obtain ⟨C,hC,hmax⟩ := mode_uniform g cp lam b d hgc hgs hgi hgb
    (fun p ↦ hlam p.2) hK (fun p ↦ hc p.2) (by
      simpa only [b,xstar,mul_div_assoc] using hsparse)
  have hfreq (p q : Fin H × I) (hpq : p≠q) :
      (lam p≠lam q ∨ ∀ l : ℤ, (l : ℝ)≠b p-b q) ∨ ∀ x, g p x*conj (g q x)=0 := by
    by_cases hh : p.1=q.1
    · left
      by_cases hl : lam p=lam q
      · right
        have hd := disjoint_centers_noninteger
          (div_nonneg (abs_nonneg (lam p)) (Nat.cast_nonneg H))
          (div_nonneg (abs_nonneg (lam q)) (Nat.cast_nonneg H))
          (hpack p.1 q.1 p.2 q.2 hpq)
        have he : b p-b q=α p-α q := by dsimp [b]; rw [hh,hl]; ring
        simpa only [he] using hd
      · exact Or.inl hl
    · right
      intro x
      have hh' := blocks_disjoint hH χ hχi hh x
      simp only [g,Complex.conj_ofReal,← Complex.ofReal_mul,hh',Complex.ofReal_zero]
  have henergy := labels_energy lp hlp g cp lam b d hgc hgs hgi hgb hfreq
  let L := (∑ h : Fin H, ∫ x : ℝ, (χ h x)^2)*(∑ i, ‖c i‖^2)
  have hL : (∑ p : Fin H × I, ‖cp p‖^2*(∫ x : ℝ, ‖g p x‖^2))=L := by
    simp only [cp,g,Complex.norm_real,Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]
    simp only [L,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hL] at henergy
  let X (N : ℕ) (k : Fin N) (l : ℕ) := modeSum g (select lp cp l) lam b d N k
  have hmode (N : ℕ) (hN : 1≤N) (k : Fin N) (l : ℕ) :
      X N k l=
      ∑ h, (χ h ((k : ℝ)/N) : ℂ)*(∑ i, select label c l i*mFourier (a i)
        (fun j ↦ (((k : ℝ)*θ h j+(N : ℝ)/2*v j*((k : ℝ)/N-xstar h)^2 : ℝ) : UnitAddCircle))) := by
    simp only [X,modeSum,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    rw [mFourier_chirp (a i) (θ h) v (show 0<N by omega)]
    dsimp [g,cp,select,lp,lam,lam₀,b,d,α]
    ring
  refine ⟨X,L,C,hC,mul_le_mul_of_nonneg_right hχm.le
    (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)),?_,henergy,?_⟩
  · intro N hN k
    rw [show X N k = _ from funext (hmode N hN k)]
    exact fits_sum hH (fun h ↦ χ h ((k : ℝ)/N))
      (fun h l ↦ ∑ i, select label c l i*mFourier (a i)
        (fun j ↦ (((k : ℝ)*θ h j+(N : ℝ)/2*v j*((k : ℝ)/N-xstar h)^2 : ℝ) : UnitAddCircle)))
      (fun h ↦ hχb h _) (fun h ↦ hfit _) (fun i j hn ↦ blocks_disjoint hH χ hχi hn _)
  · intro N hN z hz t ht
    simp only [X, mode_poly lp hlp]
    exact hmax _ (by intro i; simp [hz]) N hN t ht

theorem label_sampler {M : ℕ} {p δ : ℝ} (P : LabelPacket M p δ) (hδ : 0<δ) (hδ20 : δ<1/20) :
    ∃ X : (N : ℕ) → Fin N → ℕ → ℂ, ∃ L C : ℝ,
      0≤C ∧ 1-7*δ≤L ∧
      (∀ N : ℕ, 1≤N → ∀ k, Fits M p δ (X N k)) ∧
      Tendsto (fun N : ℕ ↦ (∑ k : Fin N, energy M (X N k))/(N : ℝ)) atTop (𝓝 L) ∧
      ∀ N : ℕ, 1≤N → ∀ z : ℂ, ‖z‖ = 1 → ∀ t∈Set.Icc (0:ℝ) 1,
        ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N, (poly M (X N k) z)*realPhase (2*Real.pi*t*k)‖≤
          Real.sqrt ((1+δ)^3/(1-δ))+C/N := by
  classical
  let D := P.data
  let a := D.frequency
  let c := D.coefficient
  let v := D.velocity
  let lam (i : P.I) := ∑ j, (a i j : ℝ)*v j
  have hlam0 (i : P.I) : lam i≠0 := D.curvature i
  have hw : 2*∑ i, |lam i|<1 := D.width
  obtain ⟨H,hH,θ,hθ⟩ := Packing.signed_interval_packing_general a D.nonzero
    (fun i j hij t ↦ D.nonparallel j i hij.symm t) (fun i ↦ |lam i|)
    (fun i ↦ abs_pos.mpr (hlam0 i)) hw
  have hθlift (h : Fin H) (j : P.J) : ∃ t : ℝ, (t : UnitAddCircle)=θ h j :=
    QuotientAddGroup.mk_surjective (θ h j)
  choose θr hθr using hθlift
  let A (ei : Bool × P.I) := if ei.1 then a ei.2 else -a ei.2
  let Cc (ei : Bool × P.I) := if ei.1 then c ei.2 else conj (c ei.2)
  have hal (ei : Bool × P.I) : |∑ j, (A ei j : ℝ)*v j|=|lam ei.2| := by
    rcases ei with ⟨e,i⟩
    cases e <;> simp [A,lam,Finset.sum_neg_distrib]
  have hcn (ei : Bool × P.I) : ‖Cc ei‖=‖c ei.2‖ := by
    rcases ei with ⟨e,i⟩
    cases e <;> simp [Cc]
  have henergy : (∑ ei : Bool × P.I, ‖Cc ei‖^2)=2*∑ i, ‖c i‖^2 := by
    simp only [hcn,Fintype.sum_prod_type,Fintype.sum_bool]
    ring
  let label (ei : Bool × P.I) := D.label ei.2
  have hfit (y : P.J → UnitAddCircle) : Fits M p δ
      (fun l ↦ ∑ ei, select label Cc l ei * mFourier (A ei) y) := by
    convert D.fit y using 1
    funext l
    rw [← signed_fourier_sum]
    apply Finset.sum_congr rfl
    rintro ⟨e,i⟩ _
    cases e <;> by_cases he : D.label i = l <;> simp [label,Cc,select,A,a,c,he]
  have hlam (ei : Bool × P.I) : (∑ j, (A ei j : ℝ)*v j)≠0 := by
    have hh : 0 < |∑ j, (A ei j : ℝ)*v j| := by rw [hal]; exact abs_pos.mpr (hlam0 ei.2)
    exact abs_pos.mp hh
  have hwidth (ei : Bool × P.I) : |∑ j, (A ei j : ℝ)*v j|/(H : ℝ)<1 := by
    rw [hal]
    have hh := Finset.single_le_sum (fun i (_ : i∈Finset.univ) ↦ abs_nonneg (lam i)) (Finset.mem_univ ei.2)
    have hHr : (1:ℝ)≤H := by exact_mod_cast hH
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hHr) (by linarith)
  have hlift (h : Fin H) (ei : Bool × P.I) :
      (((∑ j, (A ei j : ℝ)*θr h j : ℝ)) : UnitAddCircle)=
        Packing.signedCircle ei.1 (∑ j, a ei.2 j • θ h j) := by
    rcases ei with ⟨e,i⟩
    have hh : (((∑ j, (a i j : ℝ)*θr h j : ℝ)) : UnitAddCircle)=
        ∑ j, a i j • θ h j := by
      change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) (∑ j, (a i j : ℝ)*θr h j)=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← zsmul_eq_mul,map_zsmul]
      change a i j • (θr h j : UnitAddCircle)=_
      rw [hθr]
    cases e <;> simp [A,Packing.signedCircle,Finset.sum_neg_distrib,hh]
  have hpack (h h' : Fin H) (ei ei' : Bool × P.I) (hne : (h,ei)≠(h',ei')) :
      Disjoint (Packing.circleInterval (((∑ j, (A ei j : ℝ)*θr h j : ℝ)) : UnitAddCircle)
        (|∑ j, (A ei j : ℝ)*v j|/H))
      (Packing.circleInterval (((∑ j, (A ei' j : ℝ)*θr h' j : ℝ)) : UnitAddCircle)
        (|∑ j, (A ei' j : ℝ)*v j|/H)) := by
    rw [hlift,hlift,hal,hal]
    apply hθ ei.1 ei'.1 ei.2 ei'.2 h h'
    intro he
    have he1 := congrArg (fun x : Bool × P.I × Fin H ↦ x.1) he
    have he2 := congrArg (fun x : Bool × P.I × Fin H ↦ x.2.1) he
    have he3 := congrArg (fun x : Bool × P.I × Fin H ↦ x.2.2) he
    exact hne (Prod.ext he3 (Prod.ext he1 he2))
  let K := Real.sqrt ((1+δ)^3/(1-δ))
  have hδ1 : δ<1 := by linarith
  have hbudget : 0≤(1+δ)^3/(1-δ) := by positivity
  have hc (ei : Bool × P.I) : ‖Cc ei‖/Real.sqrt |∑ j, (A ei j : ℝ)*v j|≤K := by
    rw [hal,hcn]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr (hlam0 ei.2)))).mpr
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _),show K^2=(1+δ)^3/(1-δ) by exact Real.sq_sqrt hbudget]
    exact D.size ei.2
  obtain ⟨X,L,C,hC,hL,hX,hE,hmax⟩ := sample_labels A Cc v hH θr
    label (fun ei ↦ D.label_lt ei.2) hfit hlam hwidth hpack (Real.sqrt_nonneg _) hδ hc
  refine ⟨X,L,C,hC,?_,hX,hE,hmax⟩
  rw [henergy] at hL
  have he := mul_le_mul_of_nonneg_left D.energy (show 0≤1-δ by linarith)
  have hn : 1-7*δ≤(1-δ)*(1-3*δ)^2 := by
    have hp : 0≤δ^2*(15-9*δ) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  exact hn.trans (he.trans hL)

end RankOne

end
end

/-! ## RankOne.Finite -/

/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/

/-!
# The finite theorem

First choose the number M of available offsets. For every sufficiently
large number N of columns, sample and round a model. The result has
no tower height parameter. Later we can leave room for the next value
of M when choosing the current value of N.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open Filter Complex OAI.AsymptoticallyMinimalLittlewood
open scoped Topology

lemma unitCircle_parameter {z : ℂ} (hz : ‖z‖=1) :
    ∃ t∈Set.Icc (0:ℝ) 1, z=realPhase (2*Real.pi*t) := by
  let Z : Circle := ⟨z,by change dist z 0=1; simpa using hz⟩
  let u := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm Z
  let t := AddCircle.equivIco (1:ℝ) 0 u
  refine ⟨t.val,⟨t.property.1,by simpa using t.property.2.le⟩,?_⟩
  have hu : (t.val : UnitAddCircle)=u := AddCircle.coe_equivIco
  have hs : Circle.exp (2*Real.pi*t.val)=Z := by
    rw [show 2*Real.pi*t.val=2*Real.pi/(1:ℝ)*t.val by ring]
    rw [← AddCircle.toCircle_apply_mk,hu,← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply Z
  have hcoe := congrArg (fun w : Circle ↦ (w : ℂ)) hs
  simpa only [Circle.coe_exp,realPhase,mul_comm] using hcoe.symm

lemma pow_realPhase (t : ℝ) (k : ℕ) :
    realPhase (2*Real.pi*t) ^ k = realPhase (2*Real.pi*t*k) := by
  rw [realPhase,← Complex.exp_nat_mul,realPhase]
  congr 1
  push_cast
  ring

lemma budget_sqrt {δ : ℝ} (hδ : 0 < δ) (hδ20 : δ < 1/20) :
    Real.sqrt ((1+δ)^3/(1-δ)) ≤ 1+10*δ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by linarith,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
  nlinarith [mul_pos (sq_pos_of_pos hδ) (show 0 < 77-101*δ by linarith)]

theorem finite (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Nonempty (Good ε M N) := by
  let δ := min (ε/300) (1/100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ20 : δ < 1/20 := (min_le_right _ _).trans_lt (by norm_num)
  have hu : 300*δ ≤ ε := by linarith [show δ ≤ ε/300 from min_le_left _ _]
  obtain ⟨M,p,D,hM,hp,hpd,hmp,he,he'⟩ :=
    input_exists (show 0 < δ/3 by positivity) (by linarith)
  obtain ⟨P⟩ := spread D hM hδ hδ20 (by linarith) he'
  obtain ⟨X,L,C,hC,hL,hX,hE,hmax⟩ := label_sampler P hδ hδ20
  have hc : Tendsto (fun N : ℕ ↦ C/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hc.eventually (gt_mem_nhds hδ),
    hE.eventually (lt_mem_nhds (show 1-8*δ < L by linarith))] with N hN hc' heN
  change C/(N:ℝ) < δ at hc'
  change 1-8*δ < (∑ k : Fin N, energy M (X N k))/(N:ℝ) at heN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  choose b hb hround using fun k ↦ (hX N hN k).round hM hδ20 hp (by linarith) (by linarith)
  refine ⟨⟨b,hb,X N,(fun k ↦ 20*(1+5*δ-energy M (X N k))),?_,hround,?_⟩⟩
  · intro z w hz hw
    obtain ⟨t,ht,rfl⟩ := unitCircle_parameter hw
    simp_rw [sc,pow_realPhase]
    exact (hmax N hN z hz t ht).trans (by linarith [budget_sqrt hδ hδ20])
  · rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hmul := (lt_div_iff₀ hN').mp heN
    linarith [mul_le_mul_of_nonneg_left (show 260*δ ≤ ε by linarith) hN'.le]

end RankOne

end
end

/-! ## RankOne.Band -/

/-!
# Orthogonality on a finite interval of frequencies

Band h F says F is a linear combination of the characters 0 through
h − 1. Translates on disjoint intervals are orthogonal. We will use
the resulting sum of squares for both exact copies and error terms.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev T := UnitAddCircle
abbrev haar : Measure T := AddCircle.haarAddCircle
scoped notation "Wave" => (RankOne.T → ℂ)
def char (k : ℤ) : Wave := fourier k
def coord : Wave := char 1
def diff : Wave := 1 - coord

@[simp] theorem char_zero : char 0 = 1 := by ext x; exact fourier_zero
@[simp] theorem char_norm (k : ℤ) (x : T) : ‖char k x‖ = 1 := by
  simp [char,fourier_apply]
@[simp] theorem coord_norm (x : T) : ‖coord x‖ = 1 := char_norm 1 x
@[fun_prop] theorem char_cont (k : ℤ) : Continuous (char k) := (fourier k).continuous
@[fun_prop] theorem coord_cont : Continuous coord := char_cont _
@[fun_prop] theorem diff_cont : Continuous diff := continuous_const.sub coord_cont

lemma char_add (m n : ℤ) : char (m+n) = char m * char n := by
  funext x; exact fourier_add
lemma char_nat (k : ℕ) (x : T) : char k x = coord x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,char_add,Pi.mul_apply,ih,pow_succ]; rfl

lemma ck_int {V : Type*} [NormedAddCommGroup V] {f : T → V} (h : Continuous f) :
    Integrable f haar := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def pair (f g : Wave) : ℂ := ∫ x, conj (f x) * g x ∂haar
def mass (f : Wave) : ℝ := ∫ x, ‖f x‖^2 ∂haar

lemma pair_self (f : Wave) : pair f f = (mass f : ℂ) := by
  unfold pair mass
  rw [← integral_complex_ofReal]
  simp only [Complex.conj_mul',Complex.ofReal_pow]

lemma pair_char (i j : ℤ) : pair (char i) (char j) = if i=j then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) j) i
  simpa [pair,char,fourierCoeff,fourier_neg,Pi.single_apply,eq_comm] using h

lemma pair_add_left {f g h : Wave} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : pair (f+g) h = pair f h + pair g h := by
  simp only [pair,Pi.add_apply,map_add,add_mul]
  rw [integral_add (ck_int (by fun_prop)) (ck_int (by fun_prop))]
lemma pair_add_right {f g h : Wave} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : pair f (g+h) = pair f g + pair f h := by
  simp only [pair,Pi.add_apply,mul_add]
  rw [integral_add (ck_int (by fun_prop)) (ck_int (by fun_prop))]
lemma pair_smul_left (c : ℂ) (f g : Wave) : pair (c • f) g = conj c * pair f g := by
  simp only [pair,Pi.smul_apply, smul_eq_mul, map_mul,mul_assoc,integral_const_mul]
lemma pair_smul_right (c : ℂ) (f g : Wave) : pair f (c • g) = c * pair f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

lemma mass_smul (c : ℂ) (f : Wave) : mass (c • f) = ‖c‖^2 * mass f := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,integral_const_mul]

lemma mass_shift (k : ℤ) (f : Wave) : mass (char k*f) = mass f := by
  simp only [mass,Pi.mul_apply,norm_mul,char_norm,one_mul]

lemma mass_one : mass 1 = 1 := by simp [mass]
lemma mass_diff : mass diff = 2 := by
  apply Complex.ofReal_injective
  rw [← pair_self, show diff = char 0 + (-1:ℂ) • char 1 by
    simp [diff,coord,sub_eq_add_neg]]
  rw [pair_add_left (char_cont _) (by fun_prop) (by fun_prop),
    pair_add_right (char_cont _) (char_cont _) (by fun_prop),pair_smul_left,
    pair_add_right (char_cont _) (char_cont _) (by fun_prop),pair_smul_right,pair_smul_right]
  norm_num [pair_char,-char_zero]

lemma pair_sum {ι : Type} (s : Finset ι) (F : ι → Wave) (hc : ∀ i, Continuous (F i)) :
    pair (∑ i ∈ s, F i) (∑ i ∈ s, F i) = ∑ i ∈ s, ∑ j ∈ s, pair (F i) (F j) := by
  simp only [pair, Finset.sum_apply, map_sum, Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_comm (f := fun i j ↦ ∫ x, conj (F i x) * F j x ∂haar)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    intro j _
    exact ck_int (by fun_prop)
  · intro i _
    exact ck_int (by fun_prop)

lemma mass_sum {ι : Type} [Fintype ι] (F : ι → Wave) (hc : ∀ i, Continuous (F i))
    (horth : ∀ i j, i ≠ j → pair (F i) (F j) = 0) :
    mass (∑ i, F i) = ∑ i, mass (F i) := by
  classical
  apply Complex.ofReal_injective
  rw [← pair_self, pair_sum _ _ hc,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact pair_self _
  · exact fun j _ h ↦ horth i j h.symm
  · simp

/-- Support in the half-open interval [0,h) of Fourier frequencies. -/
inductive Band (h : ℕ) : Wave → Prop where
  | atom (i : ℕ) (hi : i < h) : Band h (char i)
  | zero : Band h 0
  | add {f g} : Band h f → Band h g → Band h (f+g)
  | smul (c : ℂ) {f} : Band h f → Band h (c • f)

namespace Band

variable {f g : Wave} {h k t : ℕ}

lemma cont (hf : Band h f) : Continuous f := by
  induction hf with
  | atom i _ => exact char_cont _
  | zero => exact continuous_const
  | add _ _ hf hg => exact hf.add hg
  | smul c _ hf => exact hf.const_smul _

lemma one (hh : 0 < h) : Band h 1 := by simpa using atom (h:=h) 0 hh
lemma mono (hf : Band h f) (le : h ≤ k) : Band k f := by
  induction hf with
  | atom i hi => exact atom i (hi.trans_le le)
  | zero => exact zero
  | add _ _ a b => exact add a b
  | smul c _ a => exact smul c a

lemma sub (hf : Band h f) (hg : Band h g) : Band h (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma sum {ι : Type} {s : Finset ι} {P : ι → Wave}
    (ha : ∀ i ∈ s, Band h (P i)) : Band h (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj ↦ ha j (by simp [hj]))

lemma shift (hf : Band h f) (i : ℕ) (hi : i+h ≤ t) : Band t (char i*f) := by
  induction hf with
  | atom j hj =>
    rw [← char_add,← Nat.cast_add]
    exact atom _ (by omega)
  | zero => rw [mul_zero]; exact zero
  | add _ _ a b => rw [mul_add]; exact add a b
  | smul c _ a => rw [mul_smul_comm]; exact smul c a

lemma mul (hf : Band h f) (hg : Band k g) (ht : h+k ≤ t+1) : Band t (f*g) := by
  induction hf with
  | atom i hi => exact hg.shift i (by omega)
  | zero => rw [zero_mul]; exact zero
  | add _ _ a b => rw [add_mul]; exact add a b
  | smul c _ a => rw [smul_mul_assoc]; exact smul c a

lemma difference : Band 2 diff := by
  exact (one (by decide : 0 < 2)).sub (by simpa [coord] using atom (h:=2) 1 (by decide))

lemma atom_orth (hg : Band k g) (a j : ℕ) (hp : a < j ∨ j+k ≤ a) :
    pair (char a) (char j*g) = 0 := by
  induction hg with
  | atom b hb =>
    rw [← char_add, pair_char, ite_eq_right (by omega)]
  | zero => simp [pair]
  | add f₁ f₂ i₁ i₂ =>
    rw [mul_add, pair_add_right (char_cont _) ((char_cont _).mul f₁.cont)
      ((char_cont _).mul f₂.cont),i₁,i₂,add_zero]
  | smul c _ a => rw [mul_smul_comm,pair_smul_right,a,mul_zero]

theorem orth (hf : Band h f) (hg : Band k g) (i j : ℕ)
    (hd : i+h ≤ j ∨ j+k ≤ i) : pair (char i*f) (char j*g) = 0 := by
  induction hf with
  | atom a ha =>
    rw [← char_add,← Nat.cast_add]
    exact hg.atom_orth _ j (by omega)
  | zero => simp [pair]
  | add f₁ f₂ i₁ i₂ =>
    rw [mul_add,pair_add_left ((char_cont _).mul f₁.cont) ((char_cont _).mul f₂.cont)
      ((char_cont _).mul hg.cont),i₁,i₂,add_zero]
  | smul c _ a => rw [mul_smul_comm,pair_smul_left,a,mul_zero]

theorem mass_disjoint {ι : Type} [Fintype ι] (a : ι → ℕ) {F : ι → Wave}
    (hf : ∀ i, Band h (F i))
    (hd : ∀ i j, i ≠ j → a i+h ≤ a j ∨ a j+h ≤ a i) :
    mass (∑ i, char (a i)*F i) = ∑ i, mass (F i) := by
  rw [mass_sum _ (fun i ↦ (char_cont _).mul (hf i).cont)
    (fun i j hij ↦ (hf i).orth (hf j) _ _ (hd i j hij))]
  simp only [mass_shift]

end Band
end RankOne

end
end

/-! ## RankOne.Recipe -/

/-!
# Choose heights and control the stage polynomials

The j-th copy begins at 1 + j L + bⱼ. Here L is the column length and
bⱼ is the offset supplied by the finite theorem. This leaves space
at both ends. The lower margin will let the towers determine negative
as well as positive time coordinates.

Q s n describes the copies of tower s in tower n. Multiplication by
1 − z gives W s n, the polynomial of a difference of adjacent levels.
The two squared norms are exactly one and two.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

def rate (n : ℕ) : ℝ := (1/2 : ℝ)^n

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
lemma rate_le (n : ℕ) : rate n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma rate_succ (n : ℕ) : rate (n+1) = rate n / 2 := by
  unfold rate
  rw [pow_succ]
  ring

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def eps (n : ℕ) : ℝ := rate n ^ 4
lemma eps_pos (n : ℕ) : 0 < eps n := pow_pos (rate_pos _) _

/-- Spacer data. Every subcolumn has a spacer below it.
Additional top spacers make every fixed moment exact eventually. -/
structure Recipe where
  h : ℕ → ℕ
  M : ℕ → ℕ
  N : ℕ → ℕ
  npos : ∀ s, 0 < N s
  width : ∀ s, 0 < M s
  reserve : ∀ s, 2^(s+1) * (M s + (s+2)) ≤ h s
  update : ∀ s, h (s+1) = N s * (h s + M s + (s+2))
  G : ∀ s, Good (eps s) (M s) (N s)

theorem recipe_exists (hf : FiniteInput) : Nonempty Recipe := by
  choose M hm hh using fun n ↦ hf (eps n) (eps_pos n)
  let B (n : ℕ) := 2^(n+1)*(M n + (n+2))
  have H (n : ℕ) : ∃ N : ℕ, 0 < N ∧ B (n+1) ≤ N ∧ Nonempty (Good (eps n) (M n) N) :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (B (n+1))).and (hh n))).exists
  choose N hp hb hg using H
  let h (n : ℕ) := Nat.rec (motive := fun _ ↦ ℕ) (B 0)
    (fun k x ↦ N k * (x + M k + (k+2))) n
  refine ⟨⟨h,M,N,hp,hm,?_,fun s ↦ rfl,fun s ↦ Classical.choice (hg s)⟩⟩
  rintro (_|s)
  · exact le_rfl
  · exact (hb s).trans (Nat.le_mul_of_pos_right _ (show 0 < h s + M s + (s+2) by omega))

lemma sc_norm {N : ℕ} (hN : 0 < N) : ‖sc N‖^2 = 1/(N:ℝ) := by
  rw [sc,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,one_pow,Real.sq_sqrt (by positivity)]

namespace Recipe

variable (R : Recipe)

def step (s : ℕ) : ℕ := R.h s + R.M s + (s+2)
def base (s : ℕ) (j : Fin (R.N s)) : ℕ :=
  1 + (j.val * R.step s + (R.G s).offset j)

theorem bottom (s : ℕ) (j : Fin (R.N s)) : 1 ≤ R.base s j := by
  unfold base
  omega

theorem height (s : ℕ) : s+2 ≤ R.h s := calc
  _ ≤ R.M s + (s+2) := Nat.le_add_left _ _
  _ ≤ 2^(s+1)*(R.M s+(s+2)) := Nat.le_mul_of_pos_left _ (by positivity)
  _ ≤ R.h s := R.reserve s

theorem hpos (s : ℕ) : 0 < R.h s := by have := R.height s; omega
theorem htwo (s : ℕ) : 2 ≤ R.h s := by have := R.height s; omega

theorem gap (s : ℕ) (j : Fin (R.N s)) :
    R.base s j + (R.h s + (s+2)) ≤ (j.val+1)*R.step s := by
  have h := (R.G s).small j
  unfold base
  rw [Nat.succ_mul]
  unfold step
  omega

theorem pad (s : ℕ) (j : Fin (R.N s)) :
    R.base s j + (R.h s + (s+2)) ≤ R.h (s+1) := by
  rw [R.update]
  exact (R.gap s j).trans (Nat.mul_le_mul_right _ j.isLt)

theorem inc (s : ℕ) : R.h s + (s+2) ≤ R.h (s+1) := by
  have := R.pad s ⟨0,R.npos s⟩
  omega

theorem mono : Monotone R.h := monotone_nat_of_le_succ (fun s ↦ by have := R.inc s; omega)

theorem spaced (s : ℕ) (i j : Fin (R.N s)) (h : i < j) :
    R.base s i + (R.h s + (s+2)) ≤ R.base s j :=
  (R.gap s i).trans ((Nat.mul_le_mul_right _ (show i.val+1 ≤ j.val from h)).trans
    (by unfold base; omega))

theorem sep (s : ℕ) (i j : Fin (R.N s)) (hne : i ≠ j) :
    R.base s i + R.h s ≤ R.base s j ∨ R.base s j + R.h s ≤ R.base s i := by
  rcases lt_or_gt_of_ne hne with h | h
  · left; have := R.spaced s i j h; omega
  · right; have := R.spaced s j i h; omega

lemma overhead (s : ℕ) :
    (R.M s : ℝ) + ((s:ℝ)+2) ≤ rate (s+1) * R.h s := by
  have hr : (2:ℝ)^(s+1) * (↑(R.M s)+((s:ℝ)+2)) ≤ R.h s := by exact_mod_cast R.reserve s
  unfold rate
  rw [div_pow,one_pow,one_div,le_inv_mul_iff₀ (by positivity)]
  exact hr

theorem coverage (s : ℕ) :
    (1-rate (s+1)) * (R.h (s+1) : ℝ) ≤ (R.N s : ℝ)*R.h s := by
  rw [R.update, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  have ho := R.overhead s
  have h0 := rate_pos (s+1)
  have h : (1-rate (s+1))*((R.h s:ℝ)+R.M s+((s:ℝ)+2)) ≤ R.h s := by
    nlinarith [mul_nonneg h0.le (show (0:ℝ) ≤ (R.M s:ℝ)+(s+2) by positivity)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def P (s : ℕ) : Wave := sc (R.N s) • ∑ j, char (R.base s j)

def Q (s n : ℕ) : Wave := ∏ l ∈ Finset.Ico s n, R.P l

@[simp] lemma Q_refl (s : ℕ) : R.Q s s = 1 := by simp [Q]
lemma Q_next {s n : ℕ} (hs : s ≤ n) : R.Q s (n+1) = R.P n * R.Q s n := by
  rw [Q,Q,Finset.prod_Ico_succ_top hs,mul_comm]

theorem P_band (s : ℕ) :
    Band (R.h (s+1) + 1 - (R.h s + (s+2))) (R.P s) := by
  apply Band.smul
  apply Band.sum
  intro j _
  exact Band.atom _ (by have := R.pad s j; omega)

theorem Q_band {s n : ℕ} (hs : s ≤ n) : Band (R.h n + 1 - R.h s) (R.Q s n) := by
  induction n, hs using Nat.le_induction with
  | base => rw [Q_refl]; exact Band.one (by omega)
  | succ n hs ih =>
    rw [R.Q_next hs]
    have := R.inc n
    have := R.mono hs
    exact (R.P_band n).mul ih (by omega)

theorem Q_inside {s n : ℕ} (hs : s ≤ n) : Band (R.h n - 1) (R.Q s n) :=
  (R.Q_band hs).mono (by have := R.htwo s; omega)

theorem mass_P (s : ℕ) {F : Wave} (hf : Band (R.h s) F) : mass (R.P s * F) = mass F := by
  unfold P
  rw [smul_mul_assoc,Finset.sum_mul,mass_smul,sc_norm (R.npos s),
    Band.mass_disjoint _ (fun _ ↦ hf) (R.sep s)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (R.N s:ℝ) ≠ 0 := by exact_mod_cast (R.npos s).ne'
  field_simp

theorem Q_mass {s n : ℕ} (hs : s ≤ n) : mass (R.Q s n) = 1 := by
  induction n, hs using Nat.le_induction with
  | base => rw [Q_refl,mass_one]
  | succ n hs ih =>
    rw [R.Q_next hs,R.mass_P n ((R.Q_inside hs).mono (Nat.sub_le _ _)),ih]

def W (s n : ℕ) : Wave := diff * R.Q s n

@[simp] lemma W_refl (s : ℕ) : R.W s s = diff := by simp [W]

lemma W_next {s n : ℕ} (hs : s ≤ n) : R.W s (n+1) = R.P n * R.W s n := by
  rw [W,W,R.Q_next hs,mul_left_comm]

theorem W_band {s n : ℕ} (hs : s ≤ n) : Band (R.h n) (R.W s n) :=
  Band.difference.mul (R.Q_inside hs) (by have := R.htwo n; omega)

theorem W_mass {s n : ℕ} (hs : s ≤ n) : mass (R.W s n) = 2 := by
  induction n, hs using Nat.le_induction with
  | base => rw [W_refl,mass_diff]
  | succ n hs ih =>
    rw [R.W_next hs,R.mass_P n (R.W_band hs),ih]

end Recipe
end RankOne

end
end

/-! ## RankOne.Weighted -/

/-!
# The estimate for an arbitrary earlier base

The pointwise error bound is available one column at a time. Distinct
columns occupy disjoint frequency intervals even after multiplication
by an earlier tower polynomial and by 1 − z. Orthogonality therefore
turns the sum of the column bounds into the desired integral estimate.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

def evalPoly (M : ℕ) (u : ℕ → ℂ) : Wave := ∑ i ∈ Finset.range M, u i • char i

lemma evalPoly_band (M : ℕ) (u : ℕ → ℂ) : Band M (evalPoly M u) :=
  Band.sum fun i hi ↦ (Band.atom i (Finset.mem_range.mp hi)).smul (u i)

lemma evalPoly_eq (M : ℕ) (u : ℕ → ℂ) (x : T) : evalPoly M u x = poly M u (coord x) := by
  simp only [evalPoly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,char_nat,poly]

namespace Recipe

variable (R : Recipe)

def approxCol (n : ℕ) (j : Fin (R.N n)) : Wave :=
  evalPoly (R.M n) ((R.G n).model j)

def residue (n : ℕ) (j : Fin (R.N n)) : Wave :=
  char ((R.G n).offset j) - R.approxCol n j

def V (n : ℕ) : Wave := char 1 * (sc (R.N n) • ∑ j, char (j.val * R.step n : ℕ) * R.approxCol n j)

lemma col_band (n : ℕ) (j : Fin (R.N n)) : Band (R.M n) (R.approxCol n j) :=
  evalPoly_band _ _

lemma residue_band (n : ℕ) (j : Fin (R.N n)) : Band (R.M n) (R.residue n j) :=
  (Band.atom _ ((R.G n).small j)).sub (R.col_band n j)

lemma V_cont (n : ℕ) : Continuous (R.V n) := by
  unfold V
  apply (char_cont _).mul
  apply Continuous.const_smul
  change Continuous (fun x : T ↦ (∑ j : Fin (R.N n), char (j.val * R.step n : ℕ) * R.approxCol n j) x)
  simp only [Finset.sum_apply]
  apply continuous_finsetSum
  intro i _
  exact (char_cont _).mul (R.col_band n i).cont

lemma V_bound (n : ℕ) (x : T) : ‖R.V n x‖ ≤ 1 + eps n := by
  have h := (R.G n).bound (coord x) (coord x ^ R.step n) (coord_norm x)
    (by rw [norm_pow,coord_norm,one_pow])
  rw [V,Pi.mul_apply,norm_mul,char_norm,one_mul]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,char_nat,
    approxCol,evalPoly_eq]
  convert h using 3
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,← pow_mul,Nat.mul_comm]

lemma residue_bound (n : ℕ) (j : Fin (R.N n)) (x : T) :
    ‖diff x * R.residue n j x‖^2 ≤ (R.G n).loss j := by
  simpa only [diff,residue,Pi.sub_apply,Pi.one_apply,char_nat,approxCol,evalPoly_eq]
    using (R.G n).error j (coord x) (coord_norm x)

lemma split {s n : ℕ} :
    R.W s n * (R.P n - R.V n) =
      char 1 * (sc (R.N n) • ∑ j : Fin (R.N n), char (j.val * R.step n : ℕ) * (R.W s n * R.residue n j)) := by
  rw [P,V,mul_smul_comm,mul_smul_comm,Finset.mul_sum,Finset.mul_sum,← smul_sub,mul_smul_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [base,Nat.cast_add,Nat.cast_one,Nat.cast_add,char_add,char_add,residue]
  ring

lemma step_sep (n : ℕ) (i j : Fin (R.N n)) (hne : i ≠ j) :
    i.val * R.step n + R.step n ≤ j.val * R.step n ∨
    j.val * R.step n + R.step n ≤ i.val * R.step n := by
  rw [← Nat.succ_mul,← Nat.succ_mul]
  rcases lt_or_gt_of_ne hne with h | h
  · left; exact Nat.mul_le_mul_right _ h
  · right; exact Nat.mul_le_mul_right _ h

lemma step_band {s n : ℕ} (hs : s ≤ n) (j : Fin (R.N n)) :
    Band (R.step n) (R.W s n * R.residue n j) :=
  (R.W_band hs).mul (R.residue_band n j) (by unfold step; omega)

lemma column_mass {s n : ℕ} (hs : s ≤ n) (j : Fin (R.N n)) :
    mass (R.W s n * R.residue n j) ≤ (R.G n).loss j := by
  have hq := (R.Q_band hs).cont
  have hc := (R.step_band hs j).cont
  calc
    _ ≤ ∫ x, (R.G n).loss j * ‖R.Q s n x‖ ^ 2 ∂haar := by
      refine integral_mono (ck_int (hc.norm.pow 2))
        (ck_int (continuous_const.mul (hq.norm.pow 2))) ?_
      intro x
      change ‖(R.W s n * R.residue n j) x‖ ^ 2 ≤ (R.G n).loss j * ‖R.Q s n x‖ ^ 2
      rw [W,Pi.mul_apply,Pi.mul_apply,mul_right_comm,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (R.residue_bound n j x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul,← mass,R.Q_mass hs,mul_one]

/-- A uniform estimate despite the possibly large height and the
supremum norm of the preceding product. -/
theorem weighted {s n : ℕ} (hs : s ≤ n) :
    mass (R.W s n * (R.P n - R.V n)) ≤ eps n := by
  rw [R.split, mass_shift, mass_smul,sc_norm (R.npos _),Band.mass_disjoint _ (R.step_band hs) (R.step_sep n)]
  have hn : 0 < (R.N n:ℝ) := by exact_mod_cast R.npos n
  rw [one_div,inv_mul_le_iff₀ hn]
  exact (Finset.sum_le_sum (fun j _ ↦ R.column_mass hs j)).trans (R.G n).mean

end Recipe
end RankOne

end
end

/-! ## RankOne.Change -/

/-!
# Control the change of absolute value

The current and next difference polynomials have the same squared
norm. A one-sided upper bound on the model and the weighted error
estimate now bound the distance between their absolute values. The
choice of the rate makes these distances summable.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

/-- Young's inequality with a free scale. We keep the difference of
the two masses so it will cancel after integration. -/
lemma step_arith (a b e r : ℝ) (hb : 0 ≤ b)
    (hh : b ≤ a + r^2*a + e) :
    r^2*(a-b)^2 + r^2*b^2 ≤ r^2*a^2 + r^4*(a^2+b^2) + r^4*b^2 + e^2 := by
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*r^2*b by positivity)
  linarith only [h,sq_nonneg (r^2*b-e),sq_nonneg (r^2*(a-b))]

def changeWave (A P : Wave) : Wave := fun x ↦ A x * (1 - (‖P x‖ : ℂ))

@[fun_prop] lemma change_cont {A P : Wave} (ha : Continuous A) (hp : Continuous P) :
    Continuous (changeWave A P) := by unfold changeWave; fun_prop

lemma change_norm (A P : Wave) (x : T) :
    ‖changeWave A P x‖^2 = (‖A x‖ - ‖(A*P) x‖)^2 := by
  rw [changeWave,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,Pi.mul_apply,norm_mul]
  ring

theorem mass_change {A P V : Wave} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : Continuous A) (hp : Continuous P) (hv : Continuous V)
    (hA : mass A = 2) (hP : mass (A*P) = 2)
    (hV : ∀ x, ‖V x‖ ≤ 1+r^4) (hE : mass (A*(P-V)) ≤ r^4) :
    mass (changeWave A P) ≤ (3*r)^2 := by
  have hr2 : r^4 ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by decide)
  have he (x : T) : ‖(A*P) x‖ ≤ ‖A x‖ + r^2*‖A x‖ + ‖(A*(P-V)) x‖ := by
    simp only [Pi.mul_apply,Pi.sub_apply]
    have hh := norm_sub_le (A x * V x) (-(A x*(P x-V x)))
    rw [sub_neg_eq_add,← mul_add,add_sub_cancel,norm_neg, norm_mul (A x) (V x)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left ((hV x).trans (by linarith : 1+r^4 ≤ 1+r^2))
      (norm_nonneg (A x))]
  have hbig : r^2*mass (changeWave A P) + r^2*mass (A*P) ≤
      r^2*mass A + r^4*(mass A+mass (A*P)) + r^4*mass (A*P) + mass (A*(P-V)) := by
    calc
      _ = ∫ x, r^2*‖changeWave A P x‖^2 + r^2*‖(A*P) x‖^2 ∂haar := by
        rw [integral_add,integral_const_mul,integral_const_mul]
        · rfl
        all_goals exact ck_int (by fun_prop)
      _ ≤ ∫ x, r^2*‖A x‖^2 + r^4*(‖A x‖^2+‖(A*P) x‖^2)
             + r^4*‖(A*P) x‖^2 + ‖(A*(P-V)) x‖^2 ∂haar := by
        apply integral_mono (ck_int (by fun_prop)) (ck_int (by fun_prop))
        intro x
        simp only [change_norm]
        exact step_arith _ _ _ _ (norm_nonneg _) (he x)
      _ = _ := by
        rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
          integral_const_mul,integral_add]
        · rfl
        all_goals exact ck_int (by fun_prop)
  rw [hA,hP] at hbig
  apply (mul_le_mul_iff_right₀ (show 0 < r^2 by positivity)).mp
  linarith only [hbig,hE,show 0 ≤ r^4 by positivity]

namespace Recipe

variable (R : Recipe)

lemma change_mass {s n : ℕ} (hs : s ≤ n) :
    mass (changeWave (R.W s n) (R.P n)) ≤ (3*rate n)^2 := by
  apply mass_change (rate_pos n) (rate_le n) (R.W_band hs).cont (R.P_band n).cont
    (R.V_cont n) (R.W_mass hs) _ (R.V_bound n) (R.weighted hs)
  rw [mul_comm, ← R.W_next hs, R.W_mass (hs.trans (Nat.le_succ _))]

end Recipe
end RankOne

end
end

/-! ## RankOne.Haar -/

/-!
# Characters and rotations of phase on the additive circle

Multiplication by the k-th character is an isometry on complex L².
The function phaseBack cancels the phase of a complex number. Assigning
the value one at zero keeps the factor unimodular everywhere.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev K := Lp ℂ 2 haar

lemma lp_inner (f g : K) : ⟪f,g⟫_ℂ = pair f g := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,pair,mul_comm]

lemma lp_mass (f : K) : ‖f‖^2 = mass f := by
  apply Complex.ofReal_injective
  rw [← pair_self,← lp_inner,inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow _ _

lemma lp_pair {f g : K} {F G : Wave} (hf : f =ᵐ[haar] F) (hg : g =ᵐ[haar] G) :
    ⟪f,g⟫_ℂ = pair F G := by
  rw [lp_inner]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x a b
  rw [a,b]

lemma lp_mass_of_ae {f : K} {F : Wave} (h : ∀ᵐ x ∂haar, ‖f x‖ = ‖F x‖) :
    ‖f‖^2 = mass F := by
  rw [lp_mass]
  apply integral_congr_ae
  filter_upwards [h] with x a
  rw [a]

lemma mem_unit_mul {u f : Wave} (hu : Measurable u) (hun : ∀ x, ‖u x‖ = 1)
    (hf : MemLp f 2 haar) : MemLp (u*f) 2 haar := by
  exact hf.norm.mono' (hu.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp [hun])

def mult (k : ℤ) (f : K) : K :=
  (mem_unit_mul (char_cont k).measurable (char_norm k) (Lp.memLp f)).toLp _

lemma coe_mult (k : ℤ) (f : K) : mult k f =ᵐ[haar] fun x ↦ char k x * f x :=
  MemLp.coeFn_toLp _

def mode (k : ℤ) : K →ₗᵢ[ℂ] K where
  toFun := mult k
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coe_mult k (f+g),Lp.coeFn_add f g,Lp.coeFn_add (mult k f) (mult k g),
      coe_mult k f, coe_mult k g] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at *
    rw [h1,h2,h3,h4,h5,mul_add]
  map_smul' c f := by
    change mult k (c • f) = c • mult k f
    apply Lp.ext
    filter_upwards [coe_mult k (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (mult k f),
      coe_mult k f] with x h1 h2 h3 h4
    simp only [Pi.smul_apply,smul_eq_mul] at *
    rw [h1,h2,h3,h4,mul_left_comm]
  norm_map' f := by
    change ‖mult k f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_mass f]
    apply lp_mass_of_ae
    filter_upwards [coe_mult k f] with x hx
    rw [hx,norm_mul,char_norm,one_mul]

lemma coe_mode (k : ℤ) (f : K) : mode k f =ᵐ[haar] fun x ↦ char k x * f x :=
  coe_mult k f

lemma mode_add (k l : ℤ) (f : K) : mode (k+l) f = mode k (mode l f) := by
  apply Lp.ext
  filter_upwards [coe_mode (k+l) f,coe_mode k (mode l f),coe_mode l f] with x a b c
  rw [a,b,c,char_add,Pi.mul_apply,mul_assoc]

lemma mode_fourier (k : ℤ) :
    mode k (@fourierBasis 1 _ 0) = @fourierBasis 1 _ k := by
  apply Lp.ext
  rw [coe_fourierBasis]
  filter_upwards [coe_mode k (@fourierLp 1 _ 2 _ 0),coeFn_fourierLp (T:=1) 2 0,
    coeFn_fourierLp (T:=1) 2 k] with x h1 h2 h3
  rw [h1,h2,h3,fourier_zero,mul_one]
  rfl

/-- Converse phase. Its value at zero avoids any exceptional set. -/
def phaseBack (z : ℂ) : ℂ := if z=0 then 1 else (‖z‖:ℂ)/z

lemma phaseBack_meas : Measurable phaseBack := by
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Complex.measurable_ofReal.comp measurable_id.norm).div measurable_id)

@[simp] lemma phaseBack_norm (z : ℂ) : ‖phaseBack z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz,phaseBack]
  · simp [phaseBack,hz,Complex.norm_real]

@[simp] lemma phaseBack_mul (z : ℂ) : phaseBack z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [phaseBack,hz]

end RankOne

end
end

/-! ## RankOne.Target -/

/-!
# Build the spectral vectors in a common copy of L²

At step n use a single unimodular multiplier for every earlier tower.
This leaves mixed inner products unchanged. Consecutive vectors then
differ in norm by the change in absolute value estimated previously.
Completeness gives one limit vector for each tower.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace Recipe

variable (R : Recipe)

/-- All the bases at once are compared with Fourier functions.
They must be rotated by the *same* unimodular function at level n. -/
def gauge : ℕ → Wave
  | 0 => 1
  | n+1 => fun x ↦ gauge n x * phaseBack (R.P n x)

lemma gauge_norm (n : ℕ) (x : T) : ‖R.gauge n x‖ = 1 := by
  induction n with
  | zero => simp [gauge]
  | succ n ih => simp [gauge,ih]

lemma gauge_meas (n : ℕ) : Measurable (R.gauge n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.mul (phaseBack_meas.comp (R.P_band n).cont.measurable)

lemma W_cont (s n : ℕ) : Continuous (R.W s n) := by
  by_cases h : s ≤ n
  · exact (R.W_band h).cont
  · have he : R.Q s n = 1 := by simp [Q,Finset.Ico_eq_empty_of_le (le_of_not_ge h)]
    simpa [W,he] using diff_cont

def approx (s n : ℕ) : K :=
  (mem_unit_mul (R.gauge_meas n) (R.gauge_norm n)
    ((R.W_cont s n).memLp_of_hasCompactSupport (.of_compactSpace _))).toLp _

lemma approx_ae (s n : ℕ) :
    R.approx s n =ᵐ[haar] fun x ↦ R.gauge n x * R.W s n x := MemLp.coeFn_toLp _

lemma approx_mult_ae (s n : ℕ) (k : ℤ) :
    mode k (R.approx s n) =ᵐ[haar] fun x ↦ R.gauge n x * (char k * R.W s n) x := by
  filter_upwards [coe_mode k (R.approx s n),R.approx_ae s n] with x hx hy
  rw [hx,hy,Pi.mul_apply,mul_left_comm]

lemma approx_pair (s t n : ℕ) (i j : ℤ) :
    ⟪mode i (R.approx s n),mode j (R.approx t n)⟫_ℂ =
      pair (char i * R.W s n) (char j * R.W t n) := by
  rw [lp_pair (R.approx_mult_ae s n i) (R.approx_mult_ae t n j)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',R.gauge_norm,Complex.ofReal_one,one_pow,one_mul]

theorem dist_step {s n : ℕ} (hs : s ≤ n) : dist (R.approx s n) (R.approx s (n+1)) ≤ 3*rate n := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (rate_pos n).le)).mp
  apply le_trans _ (R.change_mass hs)
  apply le_of_eq
  apply lp_mass_of_ae
  filter_upwards [Lp.coeFn_sub (R.approx s n) (R.approx s (n+1)),
    R.approx_ae s n,R.approx_ae s (n+1)] with x hx h1 h2
  rw [hx,Pi.sub_apply,h1,h2,R.W_next hs,Pi.mul_apply,gauge]
  have he : R.gauge n x * R.W s n x -
      R.gauge n x * phaseBack (R.P n x) * (R.P n x * R.W s n x) =
      R.gauge n x * changeWave (R.W s n) (R.P n) x := by
    rw [changeWave,← phaseBack_mul]
    ring
  rw [he,norm_mul,R.gauge_norm,one_mul]

lemma dist_geom (s n : ℕ) :
    dist (R.approx s (n+s)) (R.approx s (n+1+s)) ≤ (3*rate s)*(1/2 : ℝ)^n := by
  rw [show n+1+s = n+s+1 by omega]
  apply (R.dist_step (s:=s) (n:=n+s) (by omega)).trans
  simp only [rate,pow_add]
  exact le_of_eq (by ring)

theorem limit_exists (s : ℕ) : ∃ f : K, Tendsto (R.approx s) atTop (𝓝 f) := by
  have hc := cauchySeq_of_le_geometric (1/2) (3*rate s) (f := fun n ↦ R.approx s (n+s))
    (by norm_num) (R.dist_geom s)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨f,(tendsto_add_atTop_iff_nat s).mp hf⟩

def target (s : ℕ) : K := Classical.choose (R.limit_exists s)

theorem to_target (s : ℕ) : Tendsto (R.approx s) atTop (𝓝 (R.target s)) :=
  Classical.choose_spec (R.limit_exists s)

theorem dist_target (s : ℕ) : dist (R.approx s s) (R.target s) ≤ 6*rate s := by
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) (3*rate s)
    (f := fun n ↦ R.approx s (n+s)) (by norm_num) (R.dist_geom s)
    ((tendsto_add_atTop_iff_nat s).mpr (R.to_target s))
  rw [zero_add] at h
  exact h.trans_eq (by ring)

lemma target_pair (s t : ℕ) (i j : ℤ) :
    Tendsto (fun n ↦ pair (char i * R.W s n) (char j * R.W t n))
      atTop (𝓝 ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ) := by
  simp_rw [← R.approx_pair]
  exact (((mode i).continuous.tendsto _).comp (R.to_target s)).inner
    (((mode j).continuous.tendsto _).comp (R.to_target t))

end Recipe
end RankOne

end
end

/-! ## RankOne.Cyclic -/

/-!
# Measurable multiples in a closed cyclic space

For a vector w, use the finite measure with density |w|². Multiplication
by w transfers L² approximation for this measure to ordinary Haar L²
approximation. Trigonometric polynomials are dense for the weighted
measure by continuous approximation on the compact circle.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

open scoped ENNReal

lemma lp_square {ν : Measure T} (f : Lp ℂ 2 ν) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  have h : ⟪f,f⟫_ℂ = (‖f‖:ℂ)^2 := inner_self_eq_norm_sq_to_K f
  rw [← h,L2.inner_def]
  simp only [RCLike.inner_apply,Complex.mul_conj',Complex.ofReal_pow]

def density (w : K) (x : T) : ℝ≥0∞ := ENNReal.ofReal (‖w x‖^2)

abbrev weightedHaar (w : K) : Measure T := haar.withDensity (density w)

instance (w : K) : IsFiniteMeasure (weightedHaar w) :=
  isFiniteMeasure_withDensity_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)).2

lemma density_meas (w : K) : Measurable (density w) :=
  ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2).ennreal_ofReal

lemma density_fin (w : K) : ∀ᵐ x ∂haar, density w x < ∞ :=
  Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

lemma transfer_mem {g w : K} {u : Wave} (hu : Measurable u)
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) : MemLp u 2 (weightedHaar w) := by
  rw [memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable,weightedHaar,
    integrable_withDensity_iff_integrable_smul' (density_meas w) (density_fin w)]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  apply hi.congr
  filter_upwards [he] with x hx
  simp only [hx,density, ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow,mul_comm]

lemma transfer_norm {g w : K} {u : Wave} {a : Lp ℂ 2 (weightedHaar w)}
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) (ha : a =ᵐ[weightedHaar w] u) :
    ‖g‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lp_square,lp_square]
  have h : (∫ x, ‖a x‖^2 ∂weightedHaar w) = ∫ x, ‖u x‖^2 ∂weightedHaar w := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  rw [h,weightedHaar,integral_withDensity_eq_integral_toReal_smul (density_meas w) (density_fin w)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx,density, ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow,mul_comm]

abbrev fourierSpan : Submodule ℂ C(T, ℂ) := Submodule.span ℂ (Set.range (@fourier 1))

theorem dense_polys (ν : Measure T) [IsFiniteMeasure ν] :
    Dense (ContinuousMap.toLp 2 ν ℂ '' (fourierSpan : Set C(T,ℂ))) := by
  have hd : Dense (fourierSpan : Set C(T,ℂ)) := by
    intro f
    rw [← Submodule.topologicalClosure_coe]
    unfold fourierSpan
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  exact (ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).dense_image
    (ContinuousMap.toLp 2 ν ℂ).continuous hd

lemma orbit_poly (A : Submodule ℂ K) {w : K} (hm : ∀ k, mode k w ∈ A)
    {p : C(T,ℂ)} (hp : p ∈ fourierSpan) :
    ∃ v ∈ A, (v : K) =ᵐ[haar] (fun x ↦ p x*w x) := by
  induction hp using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,hm i,coe_mode i w⟩
  | zero =>
    refine ⟨0,A.zero_mem,?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 haar] with x hx
    rw [hx,Pi.zero_apply,ContinuousMap.zero_apply,zero_mul]
  | add p q _ _ ih ij =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ij
    refine ⟨a+b,A.add_mem ha hb,?_⟩
    filter_upwards [Lp.coeFn_add a b,ea,eb] with x h e1 e2
    rw [h,Pi.add_apply,ContinuousMap.add_apply,e1,e2,add_mul]
  | smul c p _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    refine ⟨c • a,A.smul_mem c ha,?_⟩
    filter_upwards [Lp.coeFn_smul c a,ea] with x h e
    rw [h,Pi.smul_apply,ContinuousMap.smul_apply,e,smul_eq_mul,smul_eq_mul,mul_assoc]

/-- Every square-integrable measurable multiple of w lies in its
closed cyclic space. The auxiliary measure absorbs the weight exactly. -/
theorem cyclic_multiple (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    {w : K} (hm : ∀ k, mode k w ∈ A) {g : K} {u : Wave} (hu : Measurable u)
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) : g ∈ A := by
  rw [← SetLike.mem_coe, ← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let h := transfer_mem hu he
  let a := h.toLp u
  obtain ⟨b,⟨p,hp,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (dense_polys (weightedHaar w) a) ε hε
  obtain ⟨v,hv,ev⟩ := orbit_poly A hm hp
  refine ⟨v,hv,?_⟩
  rw [dist_eq_norm] at hb ⊢
  apply lt_of_eq_of_lt _ hb
  apply transfer_norm (w:=w) (u:=fun x ↦ u x-p x)
  · filter_upwards [Lp.coeFn_sub g v,he,ev] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3,sub_mul]
  · filter_upwards [Lp.coeFn_sub a (ContinuousMap.toLp 2 (weightedHaar w) ℂ p),
      h.coeFn_toLp,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (weightedHaar w) p] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h3]
    exact congrArg (fun z ↦ z - p x) h2

end RankOne

end
end

/-! ## RankOne.Dense -/

/-!
# The spectral vectors and their translates are total

Undo the phase in the s-th approximation using cyclic_multiple. The
result approaches any prescribed character times 1 − z as s increases.
One more application of cyclic_multiple suffices, because 1 − z is
nonzero almost everywhere.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

lemma diff_ae : ∀ᵐ x ∂haar, diff x ≠ 0 := by
  have : Nontrivial Circle := by
    refine ⟨1,-1,fun he ↦ ?_⟩
    have hh := congrArg (fun z : Circle ↦ (z:ℂ)) he
    norm_num at hh
  have : Nontrivial T := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).toEquiv.nontrivial
  have h0 : ∀ᵐ x ∂haar, x ≠ (0:T) := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  intro he
  apply hx
  apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  apply Subtype.ext
  change 1 - coord x = 0 at he
  simpa [coord,char,fourier_one] using (sub_eq_zero.mp he).symm

def differenceVector : K :=
  (diff_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp _

lemma differenceVector_ae : differenceVector =ᵐ[haar] diff := MemLp.coeFn_toLp _

namespace Recipe

variable (R : Recipe)

/-- Remove the phase of the s-th approximation. For large s the
remaining distance from a prescribed multiple of 1-z is small. -/
lemma approximate_difference (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    (h : ∀ s k, mode k (R.target s) ∈ A) (k : ℤ) (s : ℕ) :
    ∃ v ∈ A, dist (mode k differenceVector) v ≤ 6*rate s := by
  let u : Wave := fun x ↦ char k x / R.gauge s x
  have hu : Measurable u := (char_cont k).measurable.div (R.gauge_meas s)
  have hun : ∀ x, ‖u x‖ = 1 := by
    intro x
    simp only [u,norm_div,char_norm,gauge_norm,div_one]
  let l := mem_unit_mul hu hun (Lp.memLp (R.target s))
  let v : K := l.toLp _
  have hv : v =ᵐ[haar] (fun x ↦ u x * R.target s x) := l.coeFn_toLp
  refine ⟨v,cyclic_multiple A hc (h s) hu hv,le_trans ?_ (R.dist_target s)⟩
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mode k differenceVector) v,coe_mode k differenceVector,
    differenceVector_ae,hv,Lp.coeFn_sub (R.approx s s) (R.target s),
    R.approx_ae s s] with x e1 e2 e3 e4 e5 e6
  have hg : R.gauge s x ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_norm]; exact one_ne_zero)
  have hu' : u x * R.gauge s x = char k x := div_mul_cancel₀ _ hg
  rw [e1,Pi.sub_apply,e2,e3,e4,e5,Pi.sub_apply,e6,W_refl,← hu',mul_assoc,← mul_sub,
    norm_mul,hun,one_mul]

theorem target_dense (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    (h : ∀ s k, mode k (R.target s) ∈ A) : A = ⊤ := by
  have hm : ∀ k, mode k differenceVector ∈ A := by
    intro k
    rw [← SetLike.mem_coe,← hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s,hs⟩ := ((rate_zero.const_mul 6).eventually
      (gt_mem_nhds (show (6:ℝ)*0 < ε by simpa))).exists
    obtain ⟨v,hv,hv'⟩ := R.approximate_difference A hc h k s
    exact ⟨v,hv,hv'.trans_lt hs⟩
  apply top_unique
  intro g _
  apply cyclic_multiple A hc hm ((Lp.stronglyMeasurable g).measurable.div diff_cont.measurable)
  filter_upwards [diff_ae,differenceVector_ae] with x hx he
  rw [he,Pi.div_apply,div_mul_cancel₀ _ hx]

end Recipe
end RankOne

end
end

/-! ## RankOne.Space -/

/-!
# Record tower starts at all times

A point of X gives one bit for every time in ℤ and tower in ℕ. The
shift is a measurable bijection. Each fixed separation or cutting rule
depends on finitely many bits, so its probability varies continuously
with the probability measure in the weak topology.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- A bit records the start of a copy of tower s at time k. -/
abbrev X := ℤ → ℕ → Bool

def shift (k : ℤ) (x : X) : X := fun t ↦ x (t+k)

@[simp] lemma shift_zero (x : X) : shift 0 x = x := by
  ext t s
  simp [shift]

lemma shift_add (k l : ℤ) (x : X) : shift (k+l) x = shift k (shift l x) := by
  ext t s
  simp [shift,add_assoc]

@[simp] lemma shift_left (k : ℤ) (x : X) : shift (-k) (shift k x) = x := by
  rw [← shift_add,neg_add_cancel,shift_zero]

@[simp] lemma shift_right (k : ℤ) (x : X) : shift k (shift (-k) x) = x := by
  rw [← shift_add,add_neg_cancel,shift_zero]

@[fun_prop] theorem shift_cont (k : ℤ) : Continuous (shift k) :=
  continuous_pi fun _ ↦ continuous_apply _

def move : X ≃ᵐ X where
  toFun := shift 1
  invFun := shift (-1)
  left_inv := shift_left _
  right_inv := shift_right _
  measurable_toFun := (shift_cont _).measurable
  measurable_invFun := (shift_cont _).measurable

lemma move_iter (n : ℕ) : move^[n] = shift n := by
  induction n with
  | zero => ext x t s; simp
  | succ n ih =>
    rw [Function.iterate_succ,ih,Nat.cast_succ]
    ext x t s
    rw [shift_add,Function.comp_apply]
    rfl

def mark (s : ℕ) (i : ℤ) : Set X := {x | x (-i) s = true}

lemma mark_clopen (s : ℕ) (i : ℤ) : IsClopen (mark s i) := by
  have h : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact h.preimage ((continuous_apply s).comp (continuous_apply (-i)))

lemma mark_meas (s : ℕ) (i : ℤ) : MeasurableSet (mark s i) :=
  (mark_clopen s i).isOpen.measurableSet

lemma mark_shift (s : ℕ) (i k : ℤ) (x : X) :
    shift k x ∈ mark s i ↔ x ∈ mark s (i-k) := by
  simp [mark,shift,sub_eq_add_neg,add_comm]

/-- Continuity on clopens suffices to pass all the tower identities
and lower bounds to a single limit of probability measures. -/
lemma clopen_prob {D : Set X} (hd : IsClopen D) :
    Continuous (fun p : ProbabilityMeasure X ↦ (p : Measure X).real D) := by
  let f : C(X,ℝ) := ⟨D.indicator 1,hd.continuous_indicator continuous_const⟩
  have he : (fun p : ProbabilityMeasure X ↦ (p : Measure X).real D) =
      fun p : ProbabilityMeasure X ↦ ∫ x, f x ∂(p:Measure X) :=
    funext fun p ↦ (integral_indicator_one hd.isOpen.measurableSet).symm
  rw [he]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

namespace Recipe
variable (R : Recipe)

def separated (s : ℕ) : Set X :=
  {x | ∀ i j : Fin (R.h s), x ∈ mark s i.val → x ∈ mark s j.val → i = j}

def copied (s : ℕ) : Set X :=
  {x | x ∈ mark s 0 ↔ ∃ j, x ∈ mark (s+1) (R.base s j)}

lemma separated_clopen (s : ℕ) : IsClopen (R.separated s) := by
  classical
  have he : R.separated s =
      ⋂ i : Fin (R.h s), ⋂ j : Fin (R.h s),
        if i = j then univ else (mark s i.val ∩ mark s j.val)ᶜ := by
    ext x
    simp only [separated,mem_ofPred_eq,mem_iInter]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    split <;> simp_all [imp_iff_not_or]
  rw [he]
  apply isClopen_iInter_of_finite
  intro i
  apply isClopen_iInter_of_finite
  intro j
  split
  · exact isClopen_univ
  · exact ((mark_clopen _ _).inter (mark_clopen _ _)).compl

lemma copied_clopen (s : ℕ) : IsClopen (R.copied s) := by
  let D := ⋃ j, mark (s+1) (R.base s j)
  have hd : IsClopen D := isClopen_iUnion_of_finite fun _ ↦ mark_clopen _ _
  have he : R.copied s = (mark s 0 ∩ D) ∪ ((mark s 0)ᶜ ∩ Dᶜ) := by
    ext x
    simp only [copied,D,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]
    tauto
  rw [he]
  exact ((mark_clopen s 0).inter hd).union ((mark_clopen s 0).compl.inter hd.compl)

structure Realization where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  pres : ∀ k, MeasurePreserving (shift k) μ μ
  unique : ∀ s, ∀ᵐ x ∂μ, x ∈ R.separated s
  copy : ∀ s, ∀ᵐ x ∂μ, x ∈ R.copied s
  large : ∀ s, 1-rate s ≤ (R.h s:ℝ) * μ.real (mark s 0)

attribute [instance] Realization.prob

end Recipe
end RankOne

end
end

/-! ## RankOne.Periodic -/

/-!
# A finite symbolic model

Repeat the top tower periodically. Starting at the top and descending
one stage at a time, mark each base at its prescribed offsets. All the
copies remain separated. Changing the initial residue translates the
entire configuration.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe
variable (R : Recipe)

instance hne (t : ℕ) : NeZero (R.h t) := ⟨(R.hpos t).ne'⟩

/-- Work downwards in one word of length h t, repeated periodically.
Only columns s ≤ t are used. -/
def starts (t : ℕ) (s : ℕ) : Set (ZMod (R.h t)) :=
  if hs : s < t then {u | ∃ j, u - (R.base s j:ZMod (R.h t)) ∈ starts t (s+1)}
  else {0}
termination_by t-s

lemma starts_top (t : ℕ) : R.starts t t = {0} := by
  rw [starts,dite_eq_right (lt_irrefl _)]

lemma starts_prev {s t : ℕ} (hs : s < t) (u : ZMod (R.h t)) :
    u ∈ R.starts t s ↔ ∃ j, u - (R.base s j:ZMod (R.h t)) ∈ R.starts t (s+1) := by
  rw [starts,dite_eq_left hs]
  rfl

lemma starts_unique {s t : ℕ} (hs : s ≤ t) (u : ZMod (R.h t)) :
    ∀ i j : ℕ, i < R.h s → j < R.h s →
      u - i ∈ R.starts t s → u - j ∈ R.starts t s → i = j := by
  induction hs using Nat.decreasingInduction with
  | self =>
    intro i j hi hj pi pj
    rw [starts_top,mem_singleton_iff,sub_eq_zero] at pi pj
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using
      congrArg ZMod.val (pi.symm.trans pj)
  | of_succ s hs ih =>
    intro i j hi hj pi pj
    obtain ⟨a,ha⟩ := (R.starts_prev hs _).mp pi
    obtain ⟨b,hb⟩ := (R.starts_prev hs _).mp pj
    rw [sub_sub,← Nat.cast_add] at ha hb
    have e := ih _ _ (by have := R.pad s a; omega) (by have := R.pad s b; omega) ha hb
    by_cases hab : a = b
    · subst b; omega
    · rcases R.sep s a b hab with h|h <;> omega

open Classical in
def word (t : ℕ) (u : ZMod (R.h t)) : X :=
  fun i s ↦ if u + (i:ZMod (R.h t)) ∈ R.starts t s then true else false

lemma shift_word (t : ℕ) (u : ZMod (R.h t)) (k : ℤ) :
    shift k (R.word t u) = R.word t (u+k) := by
  ext i s
  simp [shift,word,add_comm,add_assoc]

lemma mark_word (t s : ℕ) (u : ZMod (R.h t)) (i : ℕ) :
    R.word t u ∈ mark s i ↔ u - i ∈ R.starts t s := by
  simp [word,mark,sub_eq_add_neg]

lemma separated_word {s t : ℕ} (hs : s ≤ t) (u : ZMod (R.h t)) :
    R.word t u ∈ R.separated s := by
  intro i j hi hj
  exact Fin.ext (R.starts_unique hs u i j i.isLt j.isLt
    ((R.mark_word ..).mp hi) ((R.mark_word ..).mp hj))

lemma copied_word {s t : ℕ} (hs : s < t) (u : ZMod (R.h t)) :
    R.word t u ∈ R.copied s := by
  change R.word t u ∈ mark s ((0:ℕ):ℤ) ↔ _
  rw [R.mark_word,Nat.cast_zero,sub_zero,R.starts_prev hs]
  exact exists_congr fun j ↦ (R.mark_word ..).symm

lemma full_word (t : ℕ) (u : ZMod (R.h t)) :
    ∃ i : Fin (R.h t), R.word t u ∈ mark t i.val := by
  refine ⟨⟨u.val,u.val_lt⟩,?_⟩
  rw [R.mark_word,R.starts_top]
  simp

end Recipe
end RankOne

end
end

/-! ## RankOne.Average -/

/-!
# Give the finite model a uniform random origin

Averaging Dirac masses over all origins makes the period shift invariant.
Counting any selected family of levels now amounts to multiplying the
base probability by the number of selected levels.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {ι : Type} [Fintype ι] [Nonempty ι]

def average (f : ι → X) : ProbabilityMeasure X := by
  refine ⟨(Fintype.card ι:ℝ≥0∞)⁻¹ • Measure.sum (fun i ↦ Measure.dirac (f i)),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.sum_fintype,Measure.finsetSum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

lemma average_ae {f : ι → X} {p : X → Prop} (h : ∀ i, p (f i)) :
    ∀ᵐ x ∂(average f : Measure X), p x := by
  rw [ae_iff]
  change ((Fintype.card ι:ℝ≥0∞)⁻¹ • Measure.sum (fun i ↦ Measure.dirac (f i))) _ = 0
  rw [Measure.smul_apply,Measure.sum_fintype,Measure.finsetSum_apply]
  simp [Measure.dirac_apply,h]

lemma average_pres {f : ι → X} {k : ℤ} (e : ι ≃ ι) (h : ∀ i, shift k (f i) = f (e i)) :
    MeasurePreserving (shift k) (average f : Measure X) (average f : Measure X) := by
  refine ⟨(shift_cont _).measurable,?_⟩
  let ν := Measure.sum fun i ↦ Measure.dirac (f i)
  change Measure.map (shift k) ((Fintype.card ι:ℝ≥0∞)⁻¹ • ν) = _ • ν
  have hm := (shift_cont k).measurable.aemeasurable (μ:=ν)
  rw [Measure.map_smul _ hm,show Measure.map (shift k) ν = ν from ?_]
  unfold ν
  rw [Measure.map_sum hm,Measure.sum_fintype,Measure.sum_fintype]
  simp only [Measure.map_dirac,h]
  exact e.sum_comp (fun i ↦ Measure.dirac (f i))

namespace Recipe

variable (R : Recipe)
def periodic (t : ℕ) : ProbabilityMeasure X := average (R.word t)

lemma periodic_pres (t : ℕ) (k : ℤ) :
    MeasurePreserving (shift k) (R.periodic t : Measure X) (R.periodic t : Measure X) :=
  average_pres (Equiv.addRight (k : ZMod (R.h t))) (fun u ↦ R.shift_word t u k)

lemma periodic_sep {s t : ℕ} (hs : s ≤ t) :
    ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ R.separated s :=
  average_ae (R.separated_word hs)

lemma periodic_copy {s t : ℕ} (hs : s < t) :
    ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ R.copied s :=
  average_ae (R.copied_word hs)

/-- Count any selected family of levels, allowing a null exceptional set. -/
lemma count_marks {μ : Measure X} [IsProbabilityMeasure μ] {s : ℕ}
    (hp : ∀ k, MeasurePreserving (shift k) μ μ)
    (h : ∀ᵐ x ∂μ, x ∈ R.separated s)
    {α : Type} [Fintype α] (a : α → ℕ) (ha : Function.Injective a)
    (hb : ∀ i, a i < R.h s) :
    μ.real (⋃ i, mark s (a i)) = (Fintype.card α:ℝ)*μ.real (mark s 0) := by
  classical
  let D := R.separated s
  let L := fun i ↦ mark s (a i) ∩ D
  have e : (⋃ i, mark s (a i)) =ᵐ[μ] ⋃ i, L i := by
    filter_upwards [h] with x hx
    simp [L,D,hx]
  have hd : Pairwise (Function.onFun Disjoint L) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hi,hx⟩ ⟨hj,_⟩
    exact hij (ha (congrArg Fin.val (hx ⟨a i,hb i⟩ ⟨a j,hb j⟩ hi hj)))
  have ml (i) : MeasurableSet (L i) :=
    (mark_meas _ _).inter (R.separated_clopen s).isOpen.measurableSet
  rw [measureReal_congr e,measureReal_iUnion_fintype hd ml]
  have e' (i) : μ.real (L i) = μ.real (mark s 0) := by
    rw [← (hp (-(a i:ℤ))).measureReal_preimage (mark_meas s 0).nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [h] with x hx
    simp [L,D,hx,mark_shift]
  simp [e']

end Recipe
end RankOne

end
end

/-! ## RankOne.Limit -/

/-!
# Pass all finite cutting rules to a single probability measure

The fraction of the period covered by tower s is at least 1 − 2⁻ˢ,
uniformly in the final stage. Compactness gives a limit along an
ultrafilter extending the tails. The clopen constraints and shift
invariance pass to this limit.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

lemma base_lt (s : ℕ) (i : Fin (R.N s)) : R.base s i < R.h (s+1) := by
  have := R.pad s i; omega

lemma base_inj (s : ℕ) : Function.Injective (R.base s) := by
  intro i j h
  by_contra hij
  have := R.hpos s
  rcases R.sep s i j hij with h|h <;> omega

lemma split_width {μ : Measure X} [IsProbabilityMeasure μ] {s : ℕ}
    (hp : ∀ k, MeasurePreserving (shift k) μ μ)
    (hs : ∀ᵐ x ∂μ, x ∈ R.separated (s+1)) (hc : ∀ᵐ x ∂μ, x ∈ R.copied s) :
    μ.real (mark s 0) = (R.N s : ℝ)*μ.real (mark (s+1) 0) := by
  have h := R.count_marks hp hs (R.base s) (R.base_inj s) (R.base_lt s)
  rw [Fintype.card_fin] at h
  rw [← h]
  apply measureReal_congr
  filter_upwards [hc] with x hx
  exact propext (hx.trans mem_iUnion.symm)

lemma large_periodic {s t : ℕ} (hs : s ≤ t) :
    1-rate s ≤ (R.h s:ℝ)*(R.periodic t : Measure X).real (mark s 0) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    have h := R.count_marks (R.periodic_pres t) (R.periodic_sep (le_refl t))
      Fin.val Fin.val_injective (fun i : Fin (R.h t) ↦ i.isLt)
    have hu : (⋃ i : Fin (R.h t), mark t i.val) =ᵐ[(R.periodic t : Measure X)] univ := by
      apply average_ae (f:=R.word t)
      intro u
      exact propext ⟨fun _ ↦ trivial,fun _ ↦ mem_iUnion.mpr (R.full_word t u)⟩
    rw [Fintype.card_fin,measureReal_congr hu,measureReal_def,measure_univ,
      ENNReal.toReal_one] at h
    rw [← h]
    exact sub_le_self _ (rate_pos _).le
  | of_succ s hs ih =>
    let μ := (R.periodic t : Measure X)
    rw [R.split_width (R.periodic_pres t) (R.periodic_sep hs) (R.periodic_copy hs),
      ← mul_assoc,mul_comm (R.h s:ℝ)]
    have hp : 0 ≤ 1-rate (s+1) := sub_nonneg.mpr (rate_le _)
    have h := mul_le_mul_of_nonneg_right (R.coverage s) (measureReal_nonneg (μ:=μ) (s:=mark (s+1) 0))
    rw [mul_assoc] at h
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih hp).trans h)
    rw [rate_succ]
    nlinarith [sq_nonneg (rate s)]

lemma limit_ae {F : Filter ℕ} [F.NeBot] (hle : F ≤ atTop)
    {p : ProbabilityMeasure X} (ht : Tendsto R.periodic F (𝓝 p))
    {D : Set X} (hD : IsClopen D)
    (h : ∀ᶠ t in atTop, ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ D) :
    ∀ᵐ x ∂(p:Measure X), x ∈ D := by
  have ht' := ((clopen_prob hD.compl).tendsto p).comp ht
  rw [ae_iff]
  change (p:Measure X) Dᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.filter_mono hle] with t ht
  exact ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp ht)).symm

/-- A cluster point keeps every finite-scale cutting rule. -/
theorem realize : Nonempty R.Realization := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hle : (F:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨p,_,hp⟩ := isCompact_univ.ultrafilter_le_nhds' (F.map R.periodic) univ_mem
  have ht : Tendsto R.periodic (F:Filter ℕ) (𝓝 p) := hp
  refine ⟨⟨p,inferInstance,?_,?_,?_,?_⟩⟩
  · intro k
    refine ⟨(shift_cont k).measurable,?_⟩
    have hk := ((ProbabilityMeasure.continuous_map (shift_cont k)).tendsto p).comp ht
    have e : p.map (shift k) = p := by
      refine tendsto_nhds_unique hk (ht.congr' ?_)
      exact Eventually.of_forall fun t ↦ Subtype.ext (R.periodic_pres t k).map_eq.symm
    exact congrArg ProbabilityMeasure.toMeasure e
  · intro s
    apply R.limit_ae hle ht (R.separated_clopen s)
    filter_upwards [eventually_ge_atTop s] with t ht
    exact R.periodic_sep ht
  · intro s
    apply R.limit_ae hle ht (R.copied_clopen s)
    filter_upwards [eventually_gt_atTop s] with t ht
    exact R.periodic_copy ht
  · intro s
    apply ge_of_tendsto ((((clopen_prob (mark_clopen s 0)).tendsto p).comp ht).const_mul _)
    filter_upwards [(eventually_ge_atTop s).filter_mono hle] with t ht
    exact R.large_periodic ht

end Recipe
end RankOne

end
end

/-! ## RankOne.Tower -/

/-!
# Obtain genuine disjoint towers

Intersect the full-measure sets where the cutting rules hold at all
times. This set is invariant. Restrict the marked bases to it, so that
the level equations hold as identities of sets. Compute their widths
and bound the measure of the remainder.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

/-- Remove one invariant null set, so all tower identities hold literally. -/
def valid : Set X :=
  {x | ∀ (k : ℤ) (s : ℕ), shift k x ∈ R.separated s ∧ shift k x ∈ R.copied s}

lemma valid_meas : MeasurableSet R.valid := by
  have e : R.valid = ⋂ k : ℤ, ⋂ s : ℕ, shift k ⁻¹' (R.separated s ∩ R.copied s) := by
    ext x
    simp [valid]
  rw [e]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun s ↦
    (((R.separated_clopen s).inter (R.copied_clopen s)).preimage
      (shift_cont k)).isOpen.measurableSet

lemma valid_shift (k : ℤ) (x : X) : shift k x ∈ R.valid ↔ x ∈ R.valid := by
  have h (l : ℤ) (y : X) (hy : y ∈ R.valid) : shift l y ∈ R.valid := by
    intro m s
    rw [← shift_add]
    exact hy (m+l) s
  exact ⟨fun hx ↦ by simpa using h (-k) (shift k x) hx, h k x⟩

def level (s : ℕ) (i : ℤ) : Set X := mark s i ∩ R.valid

abbrev floorSet (s : ℕ) (i : Fin (R.h s)) := R.level s i.val

def tower (s : ℕ) := ⋃ i, R.floorSet s i

lemma level_meas (s : ℕ) (i : ℤ) : MeasurableSet (R.level s i) :=
  (mark_meas _ _).inter R.valid_meas

lemma tower_meas (s : ℕ) : MeasurableSet (R.tower s) :=
  MeasurableSet.iUnion fun _ ↦ R.level_meas _ _

lemma level_shift (s : ℕ) (i k : ℤ) (x : X) :
    shift k x ∈ R.level s i ↔ x ∈ R.level s (i-k) := by
  simp only [level,mem_inter_iff,mark_shift,valid_shift]

lemma level_back (s : ℕ) (i : ℤ) : shift (-i) ⁻¹' R.level s 0 = R.level s i := by
  ext x
  simp [level_shift]

lemma level_iter (s i : ℕ) : move^[i] '' R.level s 0 = R.level s i := by
  rw [move_iter]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [level_shift,sub_self]
  · intro hx
    exact ⟨shift (-(i:ℤ)) x,by simpa only [level_shift,sub_neg_eq_add,zero_add] using hx,shift_right _ _⟩

lemma level_unique {s : ℕ} {x : X} {i j : Fin (R.h s)}
    (hi : x ∈ R.floorSet s i) (hj : x ∈ R.floorSet s j) : i = j := by
  have h : x ∈ R.separated s := by simpa using (hi.2 0 s).1
  exact h i j hi.1 hj.1

lemma floors_disjoint (s : ℕ) : Pairwise (Function.onFun Disjoint (R.floorSet s)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (R.level_unique hi hj)

lemma level_copies (s : ℕ) (i : ℤ) (x : X) :
    x ∈ R.level s i ↔ ∃ j, x ∈ R.level (s+1) (R.base s j + i) := by
  by_cases hx : x ∈ R.valid
  · have hc := (hx (-i) s).2
    change shift (-i) x ∈ mark s 0 ↔ ∃ j, shift (-i) x ∈ mark (s+1) (R.base s j) at hc
    simpa [level,hx,mark_shift] using hc
  · simp [level,hx]

lemma level_union (s : ℕ) :
    R.level s 0 = ⋃ j, R.level (s+1) (R.base s j) := by
  ext x
  simpa only [add_zero,mem_iUnion] using R.level_copies s 0 x

namespace Realization
variable {R : Recipe} (S : R.Realization)

lemma valid_ae : ∀ᵐ x ∂S.μ, x ∈ R.valid := by
  change ∀ᵐ x ∂S.μ, ∀ k s, _
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro s
  exact (S.pres k).quasiMeasurePreserving.ae ((S.unique s).and (S.copy s))

lemma mark_eq (s : ℕ) (i : ℤ) : R.level s i =ᵐ[S.μ] mark s i := by
  filter_upwards [S.valid_ae] with x hx
  simp [level,hx]

def width (s : ℕ) : ℝ := S.μ.real (R.level s 0)

lemma width_mark (s : ℕ) : S.width s = S.μ.real (mark s 0) := measureReal_congr (S.mark_eq _ _)

lemma width_next (s : ℕ) : S.width s = R.N s * S.width (s+1) := by
  rw [width_mark,width_mark]
  exact R.split_width S.pres (S.unique _) (S.copy _)

lemma width_pos (s : ℕ) : 0 < S.width s := by
  have hs : 0 < 1-rate (s+1) := by rw [rate_succ]; linarith [rate_le s]
  have h := hs.trans_le (S.large (s+1))
  rw [width_next,width_mark]
  exact mul_pos (by exact_mod_cast R.npos s) (pos_of_mul_pos_right h (by positivity))

lemma level_width (s : ℕ) (i : ℤ) : S.μ.real (R.level s i) = S.width s := by
  rw [← R.level_back]
  exact (S.pres _).measureReal_preimage (R.level_meas _ _).nullMeasurableSet

lemma size (s : ℕ) : S.μ.real (R.tower s) = R.h s * S.width s := by
  rw [tower,measureReal_iUnion_fintype (R.floors_disjoint _) (fun _ ↦ R.level_meas _ _)]
  simp [floorSet,S.level_width]

lemma uncovered (s : ℕ) : S.μ.real (R.tower s)ᶜ ≤ rate s := by
  rw [measureReal_compl (R.tower_meas _),probReal_univ,S.size,S.width_mark]
  linarith [S.large s]

end Realization
end Recipe
end RankOne

end
end

/-! ## RankOne.Windows -/

/-!
# Why the towers generate

Two points of a level agree on larger and larger windows of coordinates.
Consequently, two disjoint compact sets eventually cannot meet the same
level. Approximate a set and its complement from inside by compact sets,
then select all levels meeting the first compact set.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

/-- Every copy has at least one unused level on *each* side. Hence
the levels eventually decide the bits in any fixed finite window. -/
lemma window {n : ℕ} {i : Fin (R.h n)} {x y : X}
    (hx : x ∈ R.floorSet n i) (hy : y ∈ R.floorSet n i)
    {s : ℕ} (hs : s ≤ n) :
    ∀ k : ℤ, (s:ℤ)-n ≤ k → k < (R.h s:ℤ) + (n-s : ℤ) →
      (x ∈ R.level s k ↔ y ∈ R.level s k) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    intro k lo hi
    let j : Fin (R.h n) := ⟨k.toNat,by omega⟩
    have e : (j.val:ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← e]
    change x ∈ R.floorSet n j ↔ y ∈ R.floorSet n j
    constructor
    · intro h; rwa [R.level_unique h hx]
    · intro h; rwa [R.level_unique h hy]
  | of_succ s hs ih =>
    intro k lo hi
    rw [level_copies,R.level_copies s k y]
    apply exists_congr
    intro j
    have := R.bottom s j
    have := R.pad s j
    exact ih _ (by omega) (by omega)

lemma bits {n : ℕ} {i : Fin (R.h n)} {x y : X}
    (hx : x ∈ R.floorSet n i) (hy : y ∈ R.floorSet n i)
    (k : ℤ) (s : ℕ) (h : s + k.natAbs ≤ n) : x k s = y k s := by
  have hv : x ∈ R.valid := hx.2
  have hw : y ∈ R.valid := hy.2
  have := R.hpos s
  have e := R.window hx hy (s:=s) (by omega) (-k) (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  simpa [level,mark,hv,hw] using e

/-- Two disjoint compact sets eventually never meet the same level. -/
theorem distinguish {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ A, ∀ y ∈ B,
      x ∈ R.floorSet n i → y ∉ R.floorSet n i := by
  by_contra h
  have bad : ∀ r : ℕ, ∃ n, r ≤ n ∧ ∃ i : Fin (R.h n), ∃ x ∈ A, ∃ y ∈ B,
      x ∈ R.floorSet n i ∧ y ∈ R.floorSet n i := by
    intro r
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp (not_eventually.mp h) r
    push Not at he
    exact ⟨n,hn,he⟩
  choose n hn i x hx y hy ex ey using bad
  obtain ⟨p,hp,φ,hφ,ht⟩ := (hA.prod hB).tendsto_subseq
    (x:=fun r ↦ (x r,y r)) (fun r ↦ ⟨hx r,hy r⟩)
  apply Set.disjoint_iff_forall_ne.mp hd hp.1 hp.2
  funext k s
  have hc : Continuous (fun z : X ↦ z k s) := (continuous_apply s).comp (continuous_apply k)
  apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp ht.fst_nhds)
    ((hc.tendsto _).comp ht.snd_nhds)
  filter_upwards [eventually_ge_atTop (s + k.natAbs)] with r hr
  exact R.bits (ex (φ r)) (ey (φ r)) k s (hr.trans ((hφ.id_le r).trans (hn (φ r))))

open Classical in
/-- Select the levels that visit a given set. -/
def visiting (n : ℕ) (A : Set X) : Finset (Fin (R.h n)) :=
  Finset.univ.filter fun i ↦ (A ∩ R.floorSet n i).Nonempty

def selected (n : ℕ) (J : Finset (Fin (R.h n))) : Set X :=
  ⋃ i ∈ J, R.floorSet n i

lemma selected_meas (n : ℕ) (J : Finset (Fin (R.h n))) :
    MeasurableSet (R.selected n J) :=
  MeasurableSet.biUnion J.countable_toSet fun _ _ ↦ R.level_meas _ _

open scoped symmDiff

lemma sandwich {A B D : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (ha : A ⊆ D) (hb : B ⊆ Dᶜ) :
    ∀ᶠ n in atTop, D ∆ R.selected n (R.visiting n A) ⊆
      (D \ A) ∪ (Dᶜ \ B) ∪ (R.tower n)ᶜ := by
  classical
  filter_upwards [R.distinguish hA hB (Set.disjoint_left.mpr fun x hx hy ↦ hb hy (ha hx))]
    with n hn
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨h,h'⟩ | ⟨h,h'⟩
  · by_cases hA' : x ∈ A
    · right
      intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      apply h'
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hA',hi⟩,hi⟩
    · exact Or.inl (Or.inl ⟨h,hA'⟩)
  · left; right
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
    obtain ⟨_,y,hy,hy'⟩ := Finset.mem_filter.mp hi
    exact ⟨h',fun hx' ↦ hn i y hy x hx' hy' hx⟩

namespace Realization
variable {R : Recipe} (S : R.Realization)

lemma inner_approx {D : Set X} (h : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∃ A, A ⊆ D ∧ IsCompact A ∧ S.μ.real (D \ A) < ε := by
  obtain ⟨A,ha,hc,hs⟩ := h.exists_isCompact_sdiff_lt (measure_ne_top S.μ _)
    (ENNReal.ofReal_ne_zero_iff.mpr he)
  refine ⟨A,ha,hc,?_⟩
  simpa [measureReal_def,ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hs

theorem approximate {D : Set X} (h : MeasurableSet D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ J, S.μ.real (D ∆ R.selected n J) < ε := by
  obtain ⟨A,ha,hA,ea⟩ := S.inner_approx h (show 0 < ε/3 by linarith)
  obtain ⟨B,hb,hB,eb⟩ := S.inner_approx h.compl (show 0 < ε/3 by linarith)
  filter_upwards [R.sandwich hA hB ha hb,rate_zero.eventually
    (gt_mem_nhds (show 0 < ε/3 by linarith))] with n hn hr
  refine ⟨R.visiting n A,(measureReal_mono hn).trans_lt ?_⟩
  apply lt_of_le_of_lt (measureReal_union_le _ _)
  have hu := measureReal_union_le (μ:=S.μ) (D \ A) (Dᶜ \ B)
  linarith [S.uncovered n]

end Realization
end Recipe
end RankOne

end
end

/-! ## RankOne.Rank -/

/-!
# Rank one and nonatomicity

The definition of IsRankOne uses forward images of the base and a
single sequence of towers for all measurable sets. Vanishing widths
and remainders also split every positive measurable set into pieces
of strictly smaller measure.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped symmDiff

/-- The same sequence of towers must approximate every measurable set.
The levels are actual forward images and are pairwise disjoint as sets. -/
def IsRankOne {Y : Type} [MeasurableSpace Y] (T : Y → Y) (μ : Measure Y) : Prop :=
  ∃ (h : ℕ → ℕ) (B : ℕ → Set Y),
    Tendsto h atTop atTop ∧
    (∀ n, 0 < h n ∧ MeasurableSet (B n) ∧ 0 < μ (B n)) ∧
    (∀ n, Pairwise (fun i j : Fin (h n) ↦
      Disjoint (T^[i.val] '' B n) (T^[j.val] '' B n))) ∧
    Tendsto (fun n ↦ μ.real (⋃ i : Fin (h n), T^[i.val] '' B n)) atTop (𝓝 1) ∧
    ∀ D : Set Y, MeasurableSet D → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ J : Finset (Fin (h n)),
        μ.real (D ∆ (⋃ i ∈ J, T^[i.val] '' B n)) < ε

/-- Nonatomicity in its splitting formulation. -/
def Atomless {Y : Type} [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ D : Set Y, MeasurableSet D → 0 < μ D →
    ∃ E : Set Y, MeasurableSet E ∧ E ⊆ D ∧ 0 < μ E ∧ μ E < μ D

namespace Recipe

lemma heights (R : Recipe) : Tendsto R.h atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n ↦ by have := R.height n; change n ≤ _; omega) tendsto_id

namespace Realization
variable {R : Recipe} (S : R.Realization)

theorem exhaustive : Tendsto (fun n ↦ S.μ.real (R.tower n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ 1-rate n) atTop (𝓝 1) := by simpa using (rate_zero.const_sub 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n ↦ by rw [S.size,S.width_mark]; exact S.large n) (fun n ↦ measureReal_le_one)

theorem rank_one : IsRankOne move S.μ := by
  refine ⟨R.h,fun n ↦ R.level n 0,R.heights,?_,?_,?_,?_⟩
  · intro n
    refine ⟨R.hpos n,R.level_meas _ _,pos_iff_ne_zero.mpr fun he ↦ ?_⟩
    exact (S.width_pos n).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he)
  · intro n
    simp only [R.level_iter]
    exact R.floors_disjoint n
  · simp only [R.level_iter]
    exact S.exhaustive
  · intro D hD ε hε
    simp only [R.level_iter]
    exact S.approximate hD hε

theorem width_zero : Tendsto S.width atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ (R.h n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp R.heights)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun n ↦ (S.width_pos n).le
  · intro n
    change S.width n ≤ (R.h n:ℝ)⁻¹
    rw [← one_div,le_div_iff₀ (by exact_mod_cast R.hpos n),mul_comm,← S.size]
    exact measureReal_le_one

theorem atomless : Atomless S.μ := by
  intro D hD hp
  have hd : 0 < S.μ.real D := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨n,h1,h2⟩ := ((S.width_zero.eventually (gt_mem_nhds hd)).and
    (rate_zero.eventually (gt_mem_nhds hd))).exists
  have hi : ∃ i, 0 < S.μ (D ∩ R.floorSet n i) := by
    by_contra! he
    have hn : S.μ (D ∩ R.tower n) = 0 := by
      rw [tower,Set.inter_iUnion]
      exact measure_iUnion_null fun i ↦ nonpos_iff_eq_zero.mp (he i)
    have hs : D ⊆ D ∩ R.tower n ∪ (R.tower n)ᶜ := by
      intro x hx
      by_cases h : x ∈ R.tower n
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    have hm := (measureReal_mono (μ:=S.μ) hs).trans (measureReal_union_le _ _)
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hn,zero_add] at hm
    exact h2.not_ge (hm.trans (S.uncovered n))
  obtain ⟨i,hi⟩ := hi
  refine ⟨_,hD.inter (R.level_meas _ _),inter_subset_left,hi,?_⟩
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply lt_of_le_of_lt (measureReal_mono inter_subset_right)
  rwa [S.level_width]

theorem nullSingleton : NullSingletonClass S.μ := by
  constructor
  intro x
  by_contra h
  obtain ⟨E,_,he,hp,hl⟩ :=
    S.atomless {x} (measurableSet_singleton _) (pos_iff_ne_zero.mpr h)
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hp.ne'
  have hxy : y = x := he hy
  subst y
  exact hl.not_ge (measure_mono (singleton_subset_iff.mpr hy))

end Realization
end Recipe
end RankOne

end
end

/-! ## RankOne.Indicators -/

/-!
# Indicators and the mean-zero space

Use indicator vectors in complex L² to turn symmetric differences into
squared distances. Integration is the inner product against the constant
one. Its kernel is complete, and all measurable indicators together
determine any L² vector.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

abbrev Hilb {Y : Type} [MeasurableSpace Y] (μ : Measure Y) := Lp ℂ 2 μ

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {A B : Set Y}

def ind (h : MeasurableSet A) : Hilb μ :=
  indicatorConstLp 2 h (measure_ne_top μ _) 1

lemma ind_ae (h : MeasurableSet A) :
    ind μ h =ᵐ[μ] A.indicator (fun _ ↦ (1:ℂ)) := indicatorConstLp_coeFn

lemma ind_inner (h : MeasurableSet A) (g : Hilb μ) :
    ⟪ind μ h,g⟫_ℂ = ∫ x in A, g x ∂μ :=
  L2.inner_indicatorConstLp_one _ _ _

lemma ind_ind (h : MeasurableSet A) (k : MeasurableSet B) :
    ⟪ind μ h,ind μ k⟫_ℂ = (μ.real (A ∩ B) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _

lemma ind_sq (h : MeasurableSet A) :
    ‖ind μ h‖ ^ 2 = μ.real A := by
  have hi := ind_ind μ h h
  rw [inter_self,inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hi

lemma ind_dist (h : MeasurableSet A) (k : MeasurableSet B) :
    ‖ind μ h - ind μ k‖ ^ 2 = μ.real (A ∆ B) := by
  rw [← dist_eq_norm,ind,ind,dist_indicatorConstLp_eq_norm]
  exact ind_sq μ (h.symmDiff k)

lemma ind_congr {h : MeasurableSet A} {k : MeasurableSet B} (e : A = B) :
    ind μ h = ind μ k := by subst B; rfl

lemma ind_sum {ι : Type} {L : ι → Set Y} (hm : ∀ i, MeasurableSet (L i))
    (hd : Pairwise (Function.onFun Disjoint L)) (J : Finset ι)
    (h : MeasurableSet (⋃ i ∈ J, L i)) :
    ind μ h = ∑ i ∈ J, ind μ (hm i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,ind_congr μ (k:=MeasurableSet.empty) (by simp)]
    exact indicatorConstLp_empty
  | @insert i J hi ih =>
    have hj : MeasurableSet (⋃ j ∈ J, L j) :=
      MeasurableSet.biUnion J.countable_toSet (fun _ _ ↦ hm _)
    have he : (⋃ j ∈ insert i J, L j) = L i ∪ ⋃ j ∈ J, L j := by simp
    have hdis : Disjoint (L i) (⋃ j ∈ J, L j) := by
      simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact hd (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi,← ih hj,ind_congr μ (k:=(hm i).union hj) he]
    exact indicatorConstLp_disjoint_union _ _ _ _ hdis _

lemma ind_all {ι : Type} [Fintype ι] {L : ι → Set Y} (hm : ∀ i, MeasurableSet (L i))
    (hd : Pairwise (Function.onFun Disjoint L)) (h : MeasurableSet (⋃ i, L i)) :
    ind μ h = ∑ i, ind μ (hm i) := by
  have hj : MeasurableSet (⋃ i ∈ (Finset.univ : Finset ι), L i) := by simpa using h
  rw [← ind_sum μ hm hd Finset.univ hj]
  exact ind_congr _ (by simp)

def ones : Hilb μ := ind μ MeasurableSet.univ

lemma ones_ae : ones μ =ᵐ[μ] (fun _ ↦ (1:ℂ)) := by
  simpa [ones] using ind_ae μ MeasurableSet.univ

/-- The kernel of integration with respect to μ on complex L². -/
def meanZero : Submodule ℂ (Hilb μ) :=
  LinearMap.ker (innerSL ℂ (ones μ)).toLinearMap

instance : CompleteSpace (meanZero μ) :=
  (innerSL ℂ (ones μ)).isClosed_ker.completeSpace_coe

lemma mem_zero (g : Hilb μ) : g ∈ meanZero μ ↔ ⟪ones μ,g⟫_ℂ = 0 := Iff.rfl

lemma integral_zero (g : Hilb μ) : g ∈ meanZero μ ↔ (∫ x, g x ∂μ) = 0 := by
  rw [mem_zero,ones,ind_inner,setIntegral_univ]

lemma indicators_total {g : Hilb μ} (h : ∀ A : Set Y, ∀ hA : MeasurableSet A,
    ⟪ind μ hA,g⟫_ℂ = 0) : g = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) (by norm_num)
  · exact fun _ _ _ ↦ ((Lp.memLp g).integrable (by norm_num)).integrableOn
  · intro A hA _
    rw [← ind_inner μ hA]
    exact h A hA

end RankOne

end
end

/-! ## RankOne.Koopman -/

/-!
# The Koopman action

Pullback by the inverse shift sends the indicator of a level to the
indicator of the next level. The isometries restrict to the kernel of
integration. We identify every integer power of the restricted unitary.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- Our convention is pullback under the inverse. -/
def U (k : ℤ) : Hilb S.μ →ₗᵢ[ℂ] Hilb S.μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (shift (-k)) (S.pres _)

lemma U_ae (k : ℤ) (f : Hilb S.μ) :
    S.U k f =ᵐ[S.μ] (fun x ↦ f (shift (-k) x)) :=
  Lp.coeFn_compMeasurePreserving f (S.pres _)

@[simp] lemma U_zero (f : Hilb S.μ) : S.U 0 f = f := by
  apply Lp.ext
  simpa using S.U_ae 0 f

lemma U_add (k l : ℤ) (f : Hilb S.μ) :
    S.U (k+l) f = S.U k (S.U l f) := by
  apply Lp.ext
  filter_upwards [S.U_ae (k+l) f,S.U_ae k (S.U l f),
    (S.pres (-k)).quasiMeasurePreserving.ae (S.U_ae l f)] with x h1 h2 h3
  rw [h1,h2,h3,← shift_add,neg_add_rev]

lemma U_ind (k : ℤ) {A : Set X} (hA : MeasurableSet A) :
    S.U k (ind S.μ hA) = ind S.μ (hA.preimage (shift_cont (-k)).measurable) := by
  apply Lp.ext
  filter_upwards [S.U_ae k (ind S.μ hA),
    (S.pres (-k)).quasiMeasurePreserving.ae (ind_ae S.μ hA),
    ind_ae S.μ (hA.preimage (shift_cont (-k)).measurable)] with x h1 h2 h3
  rw [h1,h2,h3]
  exact (Set.indicator_comp_right (shift (-k)) (g:=fun _ ↦ (1:ℂ))).symm

lemma U_ones (k : ℤ) : S.U k (ones S.μ) = ones S.μ := by
  rw [ones,U_ind]
  exact ind_congr _ (by simp)

lemma U_mean (k : ℤ) (g : Hilb S.μ) : ⟪ones S.μ,S.U k g⟫_ℂ = ⟪ones S.μ,g⟫_ℂ := by
  simpa only [S.U_ones] using (S.U k).inner_map_map (ones S.μ) g

lemma U_mem (k : ℤ) {g : Hilb S.μ} (hg : g ∈ meanZero S.μ) :
    S.U k g ∈ meanZero S.μ := by
  rwa [mem_zero,U_mean,← mem_zero]

def action (k : ℤ) : meanZero S.μ ≃ₗᵢ[ℂ] meanZero S.μ where
  toFun f := ⟨S.U k f,S.U_mem k f.property⟩
  invFun f := ⟨S.U (-k) f,S.U_mem _ f.property⟩
  left_inv f := by
    apply Subtype.ext
    change S.U (-k) (S.U k f) = f
    rw [← U_add,neg_add_cancel,U_zero]
  right_inv f := by
    apply Subtype.ext
    change S.U k (S.U (-k) f) = f
    rw [← U_add,add_neg_cancel,U_zero]
  map_add' x y := Subtype.ext (map_add (S.U k) _ _)
  map_smul' c x := Subtype.ext (map_smul (S.U k) c _)
  norm_map' f := (S.U k).norm_map f

lemma action_zero : S.action 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Subtype.ext
  exact S.U_zero (f:Hilb S.μ)

lemma action_add (k l : ℤ) : S.action (k+l) = S.action k * S.action l := by
  apply LinearIsometryEquiv.ext
  intro f
  exact Subtype.ext (S.U_add k l _)

lemma action_pow (n : ℕ) : S.action 1 ^ n = S.action n := by
  induction n with
  | zero => simp [action_zero]
  | succ n ih => rw [pow_succ,ih,← action_add,Nat.cast_succ]

lemma action_zpow (k : ℤ) : S.action 1 ^ k = S.action k := by
  cases k with
  | ofNat n => exact (zpow_natCast _ n).trans (S.action_pow n)
  | negSucc n =>
    rw [zpow_negSucc,S.action_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← S.action_add,show (↑(n+1:ℕ):ℤ) + Int.negSucc n = 0 by omega,S.action_zero]

def ledge (s : ℕ) (i : ℤ) : Hilb S.μ := ind S.μ (R.level_meas s i)

lemma move_ledge (k : ℤ) (s : ℕ) : S.U k (S.ledge s 0) = S.ledge s k := by
  rw [ledge,U_ind]
  exact ind_congr _ (R.level_back s k)

lemma ledge_sum (s : ℕ) (J : Finset (Fin (R.h s))) :
    ind S.μ (R.selected_meas s J) = ∑ i ∈ J, S.ledge s i.val :=
  ind_sum _ (fun i : Fin (R.h s) ↦ R.level_meas s i.val) (R.floors_disjoint s) J _

lemma ledge_all (s : ℕ) :
    ind S.μ (R.tower_meas s) = ∑ i : Fin (R.h s), S.ledge s i.val :=
  ind_all _ (fun i : Fin (R.h s) ↦ R.level_meas s i.val) (R.floors_disjoint s) _

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Bases -/

/-!
# Normalized bases and first differences

At stage s the normalized base is the sum of its copies in the next
tower divided by the square root of their number. This is the same
normalization used in the polynomial P s. The difference of two
consecutive normalized levels has mean zero.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

def scale (s : ℕ) : ℂ := 1 / (Real.sqrt (S.width s) : ℂ)

lemma scale_ne (s : ℕ) : S.scale s ≠ 0 := by
  have hp := S.width_pos s
  exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')

lemma scale_mul (s : ℕ) : conj (S.scale s) * S.scale s * (S.width s:ℂ) = 1 := by
  have hp := S.width_pos s
  have h : (Real.sqrt (S.width s):ℂ)^2 = (S.width s:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le]
  simp only [scale,map_div₀,map_one,Complex.conj_ofReal,
    ← pow_two,div_pow,h,one_pow]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

lemma scale_next (s : ℕ) : S.scale s = sc (R.N s) * S.scale (s+1) := by
  rw [scale,scale,sc,S.width_next,Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    div_mul_div_comm,one_mul]

/-- The normalized base vector and its first difference. -/
def vec (s : ℕ) : Hilb S.μ := S.scale s • S.ledge s 0
def delta (s : ℕ) : Hilb S.μ := S.vec s - S.U 1 (S.vec s)

lemma U_vec (s : ℕ) (k : ℤ) :
    S.U k (S.vec s) = S.scale s • S.ledge s k := by
  rw [vec,map_smul,move_ledge]

lemma delta_mem (s : ℕ) : S.delta s ∈ meanZero S.μ := by
  rw [mem_zero,delta,inner_sub_right,U_mean,sub_self]

def family (s : ℕ) (k : ℤ) : meanZero S.μ :=
  ⟨S.U k (S.delta s),S.U_mem k (S.delta_mem s)⟩

lemma action_family (s : ℕ) (k l : ℤ) :
    S.action k (S.family s l) = S.family s (k+l) :=
  Subtype.ext (S.U_add k l _).symm

lemma levels_inner (s i j : ℕ) (hi : i < R.h s) (hj : j < R.h s) :
    ⟪S.U i (S.vec s),S.U j (S.vec s)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [U_vec,U_vec,inner_smul_left,inner_smul_right,ledge,ledge,ind_ind,← mul_assoc]
  split
  · next he =>
    subst j
    rw [Set.inter_self,S.level_width,S.scale_mul]
  · next he =>
    have hd : Disjoint (R.level s i) (R.level s j) :=
      R.floors_disjoint s (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) (fun h ↦ he (congrArg Fin.val h))
    simp [Set.disjoint_iff_inter_eq_empty.mp hd]

lemma ledge_next (s : ℕ) :
    S.ledge s 0 = ∑ j, S.ledge (s+1) (R.base s j) := by
  let L : Fin (R.N s) → Set X := fun j ↦ R.level (s+1) (R.base s j)
  have hm (j) : MeasurableSet (L j) := R.level_meas _ _
  have hd : Pairwise (Function.onFun Disjoint L) := by
    intro i j h
    exact R.floors_disjoint (s+1) (i:=⟨_,R.base_lt s i⟩) (j:=⟨_,R.base_lt s j⟩)
      (fun e ↦ h (R.base_inj _ (congrArg Fin.val e)))
  rw [ledge,ind_congr S.μ (k:=MeasurableSet.iUnion hm) (R.level_union s)]
  exact ind_all _ hm hd _

lemma vec_next (s : ℕ) :
    S.vec s = sc (R.N s) • ∑ j, S.U (R.base s j) (S.vec (s+1)) := by
  simp only [S.U_vec,← Finset.smul_sum,smul_smul,← S.scale_next]
  rw [vec,S.ledge_next]

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Total -/

/-!
# Totality on the probability space

A function orthogonal to all translated differences has the same
integral on every level of a given tower. The absolute integral over a
union of levels is then bounded by the absolute integral over the whole
tower. Approximate the chosen set and the whole space simultaneously.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- Orthogonality to successive differences means that the integral is
the same on every level of a given tower. -/
lemma constant_levels {g : Hilb S.μ}
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0) (s i : ℕ) :
    ⟪S.ledge s i,g⟫_ℂ = ⟪S.ledge s 0,g⟫_ℂ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hg s i
    rw [delta,map_sub,← U_add,U_vec,U_vec,inner_sub_left,inner_smul_left,inner_smul_left,
      sub_eq_zero] at h
    have hn : conj (S.scale s) ≠ 0 := by simpa using S.scale_ne s
    rw [Nat.cast_succ,← mul_left_cancel₀ hn h,ih]

lemma selected_le {g : Hilb S.μ}
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0)
    (s : ℕ) (J : Finset (Fin (R.h s))) :
    ‖⟪ind S.μ (R.selected_meas s J),g⟫_ℂ‖ ≤ ‖⟪ind S.μ (R.tower_meas s),g⟫_ℂ‖ := by
  rw [S.ledge_sum,S.ledge_all,sum_inner,sum_inner]
  simp only [S.constant_levels hg,Finset.sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast J.card_le_univ) (norm_nonneg _)

/-- A selected union and the full tower approximate a given set and
the whole space at the same time. -/
lemma annihilates {g : Hilb S.μ} (hm : g ∈ meanZero S.μ)
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0)
    {D : Set X} (hd : MeasurableSet D) {δ : ℝ} (hp : 0 < δ) :
    ‖⟪ind S.μ hd,g⟫_ℂ‖ ≤ δ*‖g‖ + δ*‖g‖ := by
  have hpos := pow_pos hp 2
  obtain ⟨s,⟨J,hJ⟩,hs⟩ := ((S.approximate hd hpos).and
    (rate_zero.eventually (gt_mem_nhds hpos))).exists
  let V := ind S.μ (R.selected_meas s J)
  let W := ind S.μ (R.tower_meas s)
  have h1 : ‖ind S.μ hd - V‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
    unfold V
    rw [ind_dist]
    exact hJ.le
  have h2 : ‖W - ones S.μ‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
    change ‖ind S.μ (R.tower_meas s) - ind S.μ MeasurableSet.univ‖^2 ≤ _
    rw [ind_dist,show R.tower s ∆ univ = (R.tower s)ᶜ by ext x; simp [mem_symmDiff]]
    exact (S.uncovered s).trans hs.le
  have h3 : ‖⟪W,g⟫_ℂ‖ ≤ δ*‖g‖ := by
    have he : ⟪W,g⟫_ℂ = ⟪W - ones S.μ,g⟫_ℂ := by
      rw [inner_sub_left,(mem_zero _ _).mp hm,sub_zero]
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  calc
    _ = ‖⟪ind S.μ hd - V,g⟫_ℂ + ⟪V,g⟫_ℂ‖ := by rw [inner_sub_left,sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      ((S.selected_le hg s J).trans h3))

theorem total {g : Hilb S.μ} (hm : g ∈ meanZero S.μ)
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0) : g = 0 := by
  apply indicators_total
  intro D hd
  apply norm_le_zero_iff.mp
  have h := rate_zero.mul_const ‖g‖
  have ht : Tendsto (fun n ↦ rate n * ‖g‖ + rate n * ‖g‖) atTop (𝓝 0) := by
    simpa using h.add h
  exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ S.annihilates hm hg hd (rate_pos n))

theorem family_dense :
    (Submodule.span ℂ (Set.range (fun p : ℕ × ℤ ↦ S.family p.1 p.2))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro g hg
  change g = 0
  apply Subtype.ext
  apply S.total g.property
  intro s k
  exact (Submodule.mem_orthogonal _ _).mp hg (S.family s k)
    (Submodule.subset_span ⟨(s,k),rfl⟩)

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Ergodicity -/

/-!
# Invariant functions are constant

A fixed mean-zero vector is orthogonal to all the differences. Totality
forces it to vanish. Applying this to centered indicators proves
ergodicity for the shift.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

lemma fixed_zero {g : Hilb S.μ} (hm : g ∈ meanZero S.μ) (he : S.U 1 g = g) :
    g = 0 := by
  apply S.total hm
  intro s k
  rw [delta,map_sub,inner_sub_left,← U_add,add_comm k 1,S.U_add 1 k,sub_eq_zero]
  simpa only [he] using ((S.U 1).inner_map_map (S.U k (S.vec s)) g).symm

lemma fixed_constant {g : Hilb S.μ} (he : S.U 1 g = g) :
    g = ⟪ones S.μ,g⟫_ℂ • ones S.μ := by
  have ho : ⟪ones S.μ,ones S.μ⟫_ℂ = 1 := by
    rw [ones,ind_ind,Set.inter_self,probReal_univ,Complex.ofReal_one]
  apply sub_eq_zero.mp
  apply S.fixed_zero
  · rw [mem_zero,inner_sub_right,inner_smul_right,ho,mul_one,sub_self]
  · rw [map_sub,map_smul,S.U_ones,he]

theorem ergodic : Ergodic move S.μ := by
  refine Ergodic.of_preimage_eq (show MeasurePreserving move S.μ S.μ from S.pres 1) ?_
  intro A ha hi
  have e : shift (-1) ⁻¹' A = A := by
    ext x
    have h : shift (-1) x ∈ move ⁻¹' A ↔ shift (-1) x ∈ A := by rw [hi]
    change shift 1 (shift (-1) x) ∈ A ↔ shift (-1) x ∈ A at h
    rw [shift_right] at h
    exact h.symm
  let c := ⟪ones S.μ,ind S.μ ha⟫_ℂ
  have he : S.U 1 (ind S.μ ha) = ind S.μ ha := by
    rw [U_ind]
    exact ind_congr _ e
  have h : ∀ᵐ x ∂S.μ, A.indicator (fun _ ↦ (1:ℂ)) x = c := by
    have hv := ind_ae S.μ ha
    rw [S.fixed_constant he] at hv
    filter_upwards [hv,Lp.coeFn_smul c (ones S.μ),ones_ae S.μ] with x hx h1 h2
    change (c • ones S.μ : Hilb S.μ) x = _ at hx
    rw [← hx,h1,Pi.smul_apply,h2,smul_eq_mul,mul_one]
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hc : c = 0
  · right
    filter_upwards [h] with x hx
    intro ha
    rw [Set.indicator_of_mem ha,hc] at hx
    exact one_ne_zero hx
  · left
    filter_upwards [h] with x hx
    by_contra ha
    rw [Set.indicator_of_notMem ha] at hx
    exact hc hx.symm

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Link -/

/-!
# Identify levels with characters at a finite stage

The relation Link keeps a record of the allowed interval of frequencies.
It is stable under linear combinations, simultaneous translation and
refinement. On the first h levels the correspondence preserves inner
products exactly.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- The linear relation sending the i-th normalized level to the i-th
character. Only the first b levels may occur. Keeping the bound explicit
lets us handle both refinement and translation. -/
inductive Link (n b : ℕ) : Hilb S.μ → Wave → Prop where
  | atom (i : ℕ) (hi : i < b) : Link n b (S.U i (S.vec n)) (char i)
  | zero : Link n b 0 0
  | add {v w F G} : Link n b v F → Link n b w G → Link n b (v+w) (F+G)
  | smul (c : ℂ) {v F} : Link n b v F → Link n b (c • v) (c • F)

namespace Link

variable {S : R.Realization} {n b t : ℕ} {v w : Hilb S.μ} {F G : Wave}

lemma band (h : S.Link n b v F) : Band b F := by
  induction h with
  | atom i hi => exact Band.atom _ hi
  | zero => exact Band.zero
  | add _ _ a b => exact a.add b
  | smul c _ a => exact a.smul c

lemma sub (h : S.Link n b v F) (g : S.Link n b w G) :
    S.Link n b (v-w) (F-G) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

lemma sum {ι : Type} {s : Finset ι} {a : ι → Hilb S.μ} {p : ι → Wave}
    (h : ∀ i ∈ s, S.Link n b (a i) (p i)) :
    S.Link n b (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma translated (h : S.Link n b v F) (k : ℕ) (hk : k+b ≤ t) :
    S.Link n t (S.U k v) (char k*F) := by
  induction h with
  | atom i hi =>
    rw [← S.U_add,← char_add,← Nat.cast_add]
    exact atom _ (by omega)
  | zero => rw [map_zero,mul_zero]; exact zero
  | add _ _ a b => rw [map_add,mul_add]; exact a.add b
  | smul c _ a => rw [map_smul,mul_smul_comm]; exact a.smul c

lemma refine (h : S.Link n b v F) (hb : b ≤ R.h n)
    (ht : ∀ j, R.base n j + R.h n ≤ t) :
    S.Link (n+1) t v (R.P n * F) := by
  induction h with
  | atom i hi =>
    rw [S.vec_next,Recipe.P,map_smul,map_sum,smul_mul_assoc,Finset.sum_mul]
    apply smul
    apply sum
    intro j _
    rw [← S.U_add,← char_add,add_comm (i:ℤ),← Nat.cast_add]
    exact atom _ (by have := ht j; omega)
  | zero => rw [mul_zero]; exact zero
  | add _ _ a b => rw [mul_add]; exact a.add b
  | smul c _ a => rw [mul_smul_comm]; exact a.smul c

lemma test_atom (g : S.Link n (R.h n) w G) (i : ℕ) (hi : i < R.h n) :
    ⟪S.U i (S.vec n),w⟫_ℂ = pair (char i) G := by
  induction g with
  | atom j hj => rw [S.levels_inner n i j hi hj,pair_char]; simp
  | zero => simp [pair]
  | add a b ha hb =>
    rw [inner_add_right,pair_add_right (char_cont _) a.band.cont b.band.cont,ha,hb]
  | smul c _ a => rw [inner_smul_right,pair_smul_right,a]

lemma gram (h : S.Link n (R.h n) v F) (g : S.Link n (R.h n) w G) :
    ⟪v,w⟫_ℂ = pair F G := by
  induction h with
  | atom i hi => exact g.test_atom i hi
  | zero => simp [pair]
  | add a b ha hb =>
    rw [inner_add_left,pair_add_left a.band.cont b.band.cont g.band.cont,ha,hb]
  | smul c _ a => rw [inner_smul_left,pair_smul_left,a]

end Link

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Gram -/

/-!
# Equality of the Gram matrices

For a fixed pair of translates there is eventually room in the tower
for every level appearing in their expansions. Use Link.gram at that
stage and pass to the limit. A common shift treats arbitrary integer
indices without a boundary term.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

lemma link_base {s n : ℕ} (h : s ≤ n) :
    S.Link n (R.h n) (S.vec s) (R.Q s n) := by
  induction n,h using Nat.le_induction with
  | base =>
    simpa using (Link.atom (S:=S) (n:=s) 0 (R.hpos s))
  | succ n h ih =>
    rw [R.Q_next h]
    exact ih.refine le_rfl (by intro j; have := R.pad n j; omega)

lemma link_inside {s n : ℕ} (h : s < n) :
    S.Link n (R.h n - (n+1)) (S.vec s) (R.Q s n) := by
  cases n with
  | zero => omega
  | succ n =>
    have hs : s ≤ n := by omega
    rw [R.Q_next hs]
    exact (S.link_base hs).refine le_rfl (by intro j; have := R.pad n j; omega)

/-- Once the top margin contains k+1 levels, no boundary error remains. -/
lemma link_shift {s n k : ℕ} (hs : s < n) (hk : k ≤ n) :
    S.Link n (R.h n) (S.U k (S.delta s)) (char k * R.W s n) := by
  have h := S.link_inside hs
  have hh := R.height n
  have a := h.translated (t:=R.h n) k (by omega)
  have b := h.translated (t:=R.h n) (k+1) (by omega)
  rw [Nat.cast_succ,char_add,S.U_add] at b
  rw [delta,map_sub,Recipe.W,diff,coord,sub_mul,one_mul,mul_sub,← mul_assoc]
  exact a.sub b

lemma gram_natural (s t i j : ℕ) :
    ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ =
    ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ := by
  have h : Tendsto (fun n ↦ pair (char i * R.W s n) (char j * R.W t n))
      atTop (𝓝 ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop s,eventually_gt_atTop t,
      eventually_ge_atTop i,eventually_ge_atTop j] with n hs ht hi hj
    exact (S.link_shift hs hi).gram (S.link_shift ht hj)
  exact tendsto_nhds_unique h (R.target_pair s t i j)

/-- Shift both indices together to bring them into the tower. -/
theorem gram (s t : ℕ) (i j : ℤ) :
    ⟪S.family s i,S.family t j⟫_ℂ =
    ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ := by
  change ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ = _
  let k := max (-i) (-j)
  rw [← (S.U k).inner_map_map,← (mode k).inner_map_map,
    ← S.U_add,← S.U_add,← mode_add,← mode_add]
  have h := S.gram_natural s t (k+i).toNat (k+j).toNat
  rwa [Int.toNat_of_nonneg (by unfold k; omega : 0 ≤ k+i),
    Int.toNat_of_nonneg (by unfold k; omega : 0 ≤ k+j)] at h

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.Extension -/

/-
Adapted in part from the cyclic isometry extension argument in
Sohail Farhangi, Mixing/CyclicIntertwiner.lean, Apache-2.0.
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
The present version works with an arbitrary total family.
-/

/-!
# Extend an isometry from a total family

Equality of Gram matrices gives equality of norms for all finitely
supported linear combinations. The extension theorem for isometries
then gives a linear isometry on the whole space, even when the family
is linearly dependent.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open scoped Topology InnerProductSpace

variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma span_dense {u : ι → E}
    (h : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    Dense (Submodule.span ℂ (Set.range u) : Set E) := by
  intro x
  rw [← Submodule.topologicalClosure_coe,h]
  exact Submodule.mem_top

/-- Equality of the Gram matrices of two families, the first one
total, determines a linear isometry. No independence is required. -/
theorem extend_gram [CompleteSpace F] (u : ι → E) (v : ι → F)
    (hd : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (he : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ) :
    ∃ J : E →ₗᵢ[ℂ] F, ∀ i, J (u i) = v i := by
  classical
  let A := Finsupp.linearCombination ℂ u
  let B := Finsupp.linearCombination ℂ v
  have ha : DenseRange A := by
    change Dense (A.range : Set E)
    rw [show A.range = _ from Finsupp.range_linearCombination ℂ]
    exact span_dense hd
  have hn (a : ι →₀ ℂ) : ‖B a‖ = ‖A a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ)]
    congr 1
    simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,he]
  refine ⟨B.extendOfIsometry ha hn,?_⟩
  intro i
  have h := B.extendOfIsometry_eq ha hn (Finsupp.single i 1)
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using h

lemma agree_on_family (u : ι → E)
    (hd : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    {J K : E →L[ℂ] F} (h : ∀ i, J (u i) = K (u i)) : J = K := by
  refine ContinuousLinearMap.ext_on (span_dense hd) ?_
  rintro _ ⟨i,rfl⟩
  exact h i

end RankOne

end
end

/-! ## RankOne.Equivalence -/

/-!
# The unitary equivalence and the orbit basis

The isometry obtained from the Gram matrices has closed range. Totality
on the circle gives surjectivity. Intertwining holds on the generating
family and hence everywhere. Pulling back the Fourier basis proves the
orbit formulation for the very same Koopman operator.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

theorem equivalence : ∃ J : meanZero S.μ ≃ₗᵢ[ℂ] K,
    ∀ k (f : meanZero S.μ), J (S.action k f) = mode k (J f) := by
  let u := fun p : ℕ × ℤ ↦ S.family p.1 p.2
  let v := fun p : ℕ × ℤ ↦ mode p.2 (R.target p.1)
  obtain ⟨I,hI⟩ := extend_gram u v S.family_dense (fun i j ↦ S.gram _ _ _ _)
  have hs : Function.Surjective I := by
    apply (LinearMap.range_eq_top (f:=I.toLinearMap)).mp
    apply R.target_dense
    · exact I.isometry.isClosedEmbedding.isClosed_range
    · exact fun s k ↦ ⟨u (s,k),hI (s,k)⟩
  let J := LinearIsometryEquiv.ofSurjective I hs
  have hj (s : ℕ) (k : ℤ) : J (S.family s k) = mode k (R.target s) := hI (s,k)
  refine ⟨J,fun k ↦ ?_⟩
  let A := I.toContinuousLinearMap.comp (S.action k).toLinearIsometry.toContinuousLinearMap
  let B := (mode k).toContinuousLinearMap.comp I.toContinuousLinearMap
  have he : A = B := by
    apply agree_on_family u S.family_dense
    rintro ⟨s,i⟩
    change J (S.action k (S.family s i)) = mode k (J (S.family s i))
    rw [S.action_family,hj,hj,mode_add]
  intro f
  exact DFunLike.congr_fun he f

/-- The inverse image of the constant Fourier function is a bilateral
wandering vector whose translates form a Hilbert basis. -/
theorem orbit_basis (J : meanZero S.μ ≃ₗᵢ[ℂ] K)
    (hJ : ∀ k (f : meanZero S.μ), J (S.action k f) = mode k (J f)) :
    ∃ (f : meanZero S.μ) (b : HilbertBasis ℤ ℂ (meanZero S.μ)),
      ∀ k : ℤ, (S.action 1 ^ k) f = b k := by
  let b : HilbertBasis ℤ ℂ (meanZero S.μ) :=
    .ofRepr (J.trans (@fourierBasis 1 _).repr)
  refine ⟨J.symm (@fourierBasis 1 _ 0),b,fun k ↦ ?_⟩
  apply J.injective
  rw [S.action_zpow,hJ,J.apply_symm_apply,mode_fourier]
  change _ = J (J.symm (@fourierBasis 1 _ k))
  rw [J.apply_symm_apply]

end Recipe.Realization
end RankOne

end
end

/-! ## RankOne.UnitCircle -/

/-!
# From the additive circle to the complex unit circle

The circle parametrization carries normalized additive Haar measure to
normalized multiplicative Haar measure. The induced unitary sends the
first character multiplier to multiplication by the complex coordinate.
-/

section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

/-- The multiplicative form of the spectral model, with total mass one. -/
abbrev circleMeasure : Measure Circle := Measure.haarMeasure ⊤

/-- Normalization is on the entire compact group. -/
lemma circle_probability : IsProbabilityMeasure circleMeasure :=
  ⟨Measure.haarMeasure_self (K₀:=⊤)⟩

def parametrization : T ≃ᵐ Circle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).toMeasurableEquiv

lemma parametrization_apply (x : T) : parametrization x = x.toCircle :=
  AddCircle.homeomorphCircle_apply _ _

lemma circle_pres : MeasurePreserving parametrization haar circleMeasure := by
  refine ⟨parametrization.measurable,?_⟩
  have : IsProbabilityMeasure circleMeasure := circle_probability
  have : IsProbabilityMeasure (haar.map parametrization) := by
    constructor
    rw [Measure.map_apply parametrization.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]
  have : Measure.IsMulLeftInvariant (haar.map parametrization) := by
    constructor
    intro z
    obtain ⟨u,rfl⟩ := parametrization.surjective z
    have e : (parametrization u * ·) ∘ parametrization = parametrization ∘ (u + ·) := by
      funext x
      simp only [Function.comp_apply,parametrization_apply,AddCircle.toCircle_add]
    rw [Measure.map_map (measurable_const_mul _) parametrization.measurable,
      e,← Measure.map_map parametrization.measurable (measurable_const_add _),
      map_add_left_eq_self]
  have : Measure.IsHaarMeasure (haar.map parametrization) :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
      (by simp) (by simp) (measure_ne_top _ _)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma inverse_pres : MeasurePreserving parametrization.symm circleMeasure haar :=
  MeasurePreserving.symm _ circle_pres

abbrev CircleSpace := Lp ℂ 2 circleMeasure

def pushCircle : K →ₗᵢ[ℂ] CircleSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ _ inverse_pres

lemma push_ae (f : K) :
    pushCircle f =ᵐ[circleMeasure] (fun z ↦ f (parametrization.symm z)) :=
  Lp.coeFn_compMeasurePreserving _ inverse_pres

lemma push_onto : Function.Surjective pushCircle := by
  intro f
  let g : K := Lp.compMeasurePreservingₗᵢ ℂ _ circle_pres f
  refine ⟨g,Lp.ext ?_⟩
  have h : g =ᵐ[haar] (fun x ↦ f (parametrization x)) :=
    Lp.coeFn_compMeasurePreserving _ circle_pres
  filter_upwards [push_ae g,inverse_pres.quasiMeasurePreserving.ae h] with z h₁ h₂
  rw [h₁,h₂,MeasurableEquiv.apply_symm_apply]

def circleEquiv : K ≃ₗᵢ[ℂ] CircleSpace := LinearIsometryEquiv.ofSurjective pushCircle push_onto

lemma circle_multiplier (f : K) :
    circleEquiv (mode 1 f) =ᵐ[circleMeasure]
      (fun z : Circle ↦ (z:ℂ) * circleEquiv f z) := by
  change pushCircle (mode 1 f) =ᵐ[circleMeasure] (fun z : Circle ↦ (z:ℂ) * pushCircle f z)
  filter_upwards [push_ae (mode 1 f),push_ae f,
    inverse_pres.quasiMeasurePreserving.ae (coe_mode 1 f)] with z e₁ e₂ e₃
  rw [e₁,e₂,e₃]
  have h : char 1 (parametrization.symm z) = (z:ℂ) := by
    rw [char,fourier_one,← parametrization_apply,MeasurableEquiv.apply_symm_apply]
  rw [h]

end RankOne

end
end

/-! ## RankOne.Orbit -/

/-!
# Why the two formulations are equivalent

For any unitary U, intertwining with the circle multiplier is equivalent
to having an orthonormal basis consisting of a single bilateral orbit.
The forward direction uses the Fourier basis. In the converse direction,
send an orbit basis to that Fourier basis and extend the intertwining
identity by continuity. No dynamical assumptions are needed.
-/

section

noncomputable section

namespace RankOne

open MeasureTheory Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma step_fourier (k : ℤ) :
    mode 1 (@fourierBasis 1 _ k) = @fourierBasis 1 _ (k + 1) := by
  rw [← mode_fourier k, ← mode_add, add_comm,
    mode_fourier]

private lemma step_power (U : E ≃ₗᵢ[ℂ] E) (f : E) (k : ℤ) :
    (U ^ (k + 1)) f = U ((U ^ k) f) := by
  rw [add_comm, zpow_add, zpow_one]
  rfl

/-- The two conclusions of Theorem 1.1 for an arbitrary unitary.
The intertwiner is onto the whole circle space. -/
theorem model_iff_orbit (U : E ≃ₗᵢ[ℂ] E) :
    (∃ W : E ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle),
      ∀ f : E, W (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
        (fun z : Circle ↦ (z : ℂ) * W f z)) ↔
    ∃ (f : E) (b : HilbertBasis ℤ ℂ E), ∀ k : ℤ, (U ^ k) f = b k := by
  constructor
  · rintro ⟨W, hW⟩
    let J := W.trans circleEquiv.symm
    have hj (f : E) : J (U f) = mode 1 (J f) := by
      apply circleEquiv.injective
      have h (g : E) : circleEquiv (J g) = W g := circleEquiv.apply_symm_apply _
      rw [h]
      apply Lp.ext
      have hm := circle_multiplier (J f)
      rw [h] at hm
      exact (hW f).trans hm.symm
    let b : HilbertBasis ℤ ℂ E := .ofRepr (J.trans (@fourierBasis 1 _).repr)
    have hb (k : ℤ) : J (b k) = @fourierBasis 1 _ k :=
      J.apply_symm_apply _
    have next_b (k : ℤ) : U (b k) = b (k + 1) := by
      apply J.injective
      rw [hj, hb, hb, step_fourier]
    refine ⟨b 0, b, fun k ↦ ?_⟩
    refine Int.induction_on k ?_ (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · rw [zpow_zero]
      rfl
    · rw [step_power, ih, next_b]
    · apply U.injective
      rw [← step_power, next_b, sub_add_cancel, ih]
  · rintro ⟨f, b, hb⟩
    let J := b.repr.trans (@fourierBasis 1 _).repr.symm
    have hj (k : ℤ) : J (b k) = @fourierBasis 1 _ k := by
      change (@fourierBasis 1 _).repr.symm (b.repr (b k)) = _
      rw [b.repr_self, HilbertBasis.repr_symm_single]
    have next_b (k : ℤ) : U (b k) = b (k + 1) := by
      rw [← hb, ← hb, step_power]
    let A := J.toLinearIsometry.toContinuousLinearMap
    have h : A.comp U.toLinearIsometry.toContinuousLinearMap =
        (mode 1).toContinuousLinearMap.comp A := by
      apply agree_on_family b b.dense_span
      intro k
      change J (U (b k)) = mode 1 (J (b k))
      rw [next_b, hj, hj, step_fourier]
    refine ⟨J.trans circleEquiv, fun g ↦ ?_⟩
    have h' : J (U g) = mode 1 (J g) := DFunLike.congr_fun h g
    change circleEquiv (J (U g)) =ᵐ[circleMeasure] (fun z ↦ (z : ℂ) * circleEquiv (J g) z)
    rw [h']
    exact circle_multiplier _

end RankOne

end
end

/-! ## RankOne -/

/-!
# A rank-one probability-preserving transformation with simple Lebesgue spectrum

Theorem 1.1, in both the multiplication and the bilateral orbit formulations.
The frequency space is the complex unit circle, with Haar measure normalized
on the whole circle. The proof uses the isomorphism with ℝ/ℤ internally.
-/

section

noncomputable section

namespace RankOne

open MeasureTheory Filter

/-- Theorem 1.1. All the witnesses, including the realization of the
probability space and the unitary equivalence, are constructed here.
The last clause gives the orbit of a single vector as a Hilbert basis. -/
theorem theorem_1_1 :
    ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
      ∃ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (τ : Y ≃ᵐ Y),
        Atomless μ ∧ NullSingletonClass μ ∧
        MeasurePreserving τ μ μ ∧ MeasurePreserving τ.symm μ μ ∧
        Ergodic τ μ ∧ IsRankOne τ μ ∧
        ∃ (U : meanZero μ ≃ₗᵢ[ℂ] meanZero μ)
          (J : meanZero μ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle)),
          (∀ f : meanZero μ, (U f : Hilb μ) =ᵐ[μ] (fun x ↦ (f : Hilb μ) (τ.symm x))) ∧
          (∀ f : meanZero μ, J (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
            (fun z : Circle ↦ (z : ℂ) * J f z)) ∧
          ∃ (f : meanZero μ) (b : HilbertBasis ℤ ℂ (meanZero μ)),
            ∀ k : ℤ, (U ^ k) f = b k := by
  obtain ⟨R⟩ := recipe_exists finite
  obtain ⟨S⟩ := R.realize
  obtain ⟨J,hJ⟩ := S.equivalence
  refine ⟨X,inferInstance,inferInstance,S.μ,S.prob,move,
    S.atomless,S.nullSingleton,S.pres 1,S.pres (-1),S.ergodic,S.rank_one,
    S.action 1,J.trans circleEquiv,?_,?_,S.orbit_basis J hJ⟩
  · intro f
    exact S.U_ae 1 f
  · intro f
    change circleEquiv (J (S.action 1 f)) =ᵐ[circleMeasure] _
    rw [hJ]
    exact circle_multiplier _

end RankOne

end
end

/-! ## Palomar.Solution -/

/-! # Theorem 1.1 with all hypotheses and conclusions expanded -/

section

namespace RankOne.Submission

open MeasureTheory Filter
open scoped Topology symmDiff

/-- An invertible ergodic rank-one probability transformation with
simple Lebesgue spectrum on the whole mean-zero space. -/
theorem theorem_1_1 :
  ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
  ∃ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (τ : Y ≃ᵐ Y),
    (∀ D : Set Y, MeasurableSet D → 0 < μ D →
      ∃ E : Set Y, MeasurableSet E ∧ E ⊆ D ∧ 0 < μ E ∧ μ E < μ D) ∧
    NullSingletonClass μ ∧
    MeasurePreserving τ μ μ ∧ MeasurePreserving τ.symm μ μ ∧ Ergodic τ μ ∧
    (∃ (h : ℕ → ℕ) (B : ℕ → Set Y),
      Tendsto h atTop atTop ∧
      (∀ n, 0 < h n ∧ MeasurableSet (B n) ∧ 0 < μ (B n)) ∧
      (∀ n, Pairwise (fun i j : Fin (h n) ↦
        Disjoint (τ^[i.val] '' B n) (τ^[j.val] '' B n))) ∧
      Tendsto (fun n ↦ μ.real (⋃ i : Fin (h n), τ^[i.val] '' B n)) atTop (𝓝 1) ∧
      ∀ D : Set Y, MeasurableSet D → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ J : Finset (Fin (h n)),
          μ.real (D ∆ (⋃ i ∈ J, τ^[i.val] '' B n)) < ε) ∧
    ∃ (H : Submodule ℂ (Lp ℂ 2 μ)) (U : H ≃ₗᵢ[ℂ] H)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle)),
      (∀ f : Lp ℂ 2 μ, f ∈ H ↔ (∫ y, f y ∂μ) = 0) ∧
      (∀ f : H, (U f : Lp ℂ 2 μ) =ᵐ[μ] (fun y ↦ (f : Lp ℂ 2 μ) (τ.symm y))) ∧
      (∀ f : H, W (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
        (fun z : Circle ↦ (z : ℂ) * W f z)) ∧
      ∃ (f : H) (b : HilbertBasis ℤ ℂ H), ∀ k : ℤ, (U ^ k) f = b k := by
  obtain ⟨Y,m,hY,μ,hμ,τ,ha,hs,hp,hi,he,hr,U,W,hu,hw,hb⟩ := RankOne.theorem_1_1
  exact ⟨Y,m,hY,μ,hμ,τ,ha,hs,hp,hi,he,hr,
    meanZero μ,U,W,integral_zero μ,hu,hw,hb⟩

end RankOne.Submission

end
