module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Szemeredi.Coin

/-! The fair product law used for the one-sided shift and first-bit flip. -/

def bit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance bit_probability : IsProbabilityMeasure bit := by
  constructor
  simp only [bit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

theorem bit_flip : bit.map Bool.not = bit := by
  have h : Measurable Bool.not := measurable_of_finite _
  unfold bit
  rw [Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable, Measure.map_smul _ h.aemeasurable,
    Measure.map_dirac' h, Measure.map_dirac' h]
  exact add_comm _ _

def law : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.infinitePi (fun _ : ℕ => bit), inferInstance⟩

theorem first_flip :
    MeasurePreserving (fun (x : ℕ → Bool) n => if n = 0 then !(x n) else x n)
      (law : Measure _) (law : Measure _) := by
  let f (n : ℕ) (b : Bool) := if n = 0 then !b else b
  have hf (n : ℕ) : Measurable (f n) := measurable_of_finite _
  have hb : (fun n => bit.map (f n)) = (fun _ : ℕ => bit) := by
    funext n
    cases n with
    | zero => exact bit_flip
    | succ n => exact Measure.map_id
  refine ⟨Measurable.of_eval fun n => (hf n).comp (measurable_pi_apply n), ?_⟩
  refine (Measure.infinitePi_map_pi (fun _ : ℕ => bit) hf).trans ?_
  change Measure.infinitePi (fun n => bit.map (f n)) = Measure.infinitePi (fun _ : ℕ => bit)
  congr 1

theorem shift :
    MeasurePreserving (fun (x : ℕ → Bool) n => x (n+1)) (law : Measure _) (law : Measure _) :=
  ⟨Measurable.of_eval fun n => measurable_pi_apply (n+1),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bit) Nat.succ_injective⟩

theorem fair :
    (law : Measure _).real {x : ℕ → Bool | x 0 = true} = 1 / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => bit) 0).measure_preimage
    (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  change ((Measure.infinitePi (fun _ : ℕ => bit)) ((fun x => x 0) ⁻¹' {true})).toReal = _
  rw [h]
  simp [bit, one_div]

theorem exists_law : ∃ μ : ProbabilityMeasure (ℕ → Bool),
    MeasurePreserving (fun (x : ℕ → Bool) n => if n = 0 then !(x n) else x n)
      (μ : Measure _) (μ : Measure _) ∧
    MeasurePreserving (fun (x : ℕ → Bool) n => x (n+1)) (μ : Measure _) (μ : Measure _) ∧
    (μ : Measure _).real {x : ℕ → Bool | x 0 = true} = 1 / 2 :=
  ⟨law, first_flip, shift, fair⟩

end Szemeredi.Coin
