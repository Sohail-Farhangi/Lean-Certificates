module
public import Szemeredi.ArrayFresh

/-! # Locality of the sampled diagram on every parent-closed subdiagram -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Diagram

variable {n : ℕ} {Ω X Y : Type*} {K : Parents n} {f : Rule K X Y}
  {C : Set (Fin n)}

theorem run_data (f : Rule K X Y) (y₀ : Y) (z : Fin n → X) (u : Fin n → unitInterval)
    (j : ℕ) : (run f y₀ j z u).2 = z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < n
    · rw [run, dite_eq_left hj]
      exact ih
    rw [run, dite_eq_right hj, ih]

theorem run_congr (y₀ : Y) (hC : ∀ i ∈ C, K i ⊆ C)
    {z z' : Fin n → X} {u u' : Fin n → unitInterval}
    (hz : EqOn z z' C) (hu : EqOn u u' C) (j : ℕ) :
    EqOn (run f y₀ j z u).1 (run f y₀ j z' u').1 C := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro i hi
    by_cases hj : j < n
    · rw [run, dite_eq_left hj, run, dite_eq_left hj]
      by_cases he : i = ⟨j,hj⟩
      · subst i
        simp only [step, write, appendSample, Function.comp_apply, Function.update_self,
          summary, run_data, hz hi, hu hi]
        exact congrArg (fun g => f ⟨j,hj⟩ ((g,z' ⟨j,hj⟩), u' ⟨j,hj⟩))
          (funext fun k => ih (hC _ hi k.prop))
      simp only [step, write, appendSample, Function.comp_apply, Function.update_of_ne he]
      exact ih hi
    rw [run, dite_eq_right hj, run, dite_eq_right hj]
    exact ih hi

variable [MeasurableSpace X] [MeasurableSpace Y]

theorem run_local {m : MeasurableSpace Ω} (hf : ∀ i, Measurable (f i)) (y₀ : Y)
    (hC : ∀ i ∈ C, K i ⊆ C) {z : Ω → Fin n → X} {u : Ω → Fin n → unitInterval}
    (hz : ∀ i ∈ C, Measurable[m] (fun w => z w i))
    (hu : ∀ i ∈ C, Measurable[m] (fun w => u w i)) (j : ℕ) :
    ∀ i ∈ C, Measurable[m] (fun w => (run f y₀ j (z w) (u w)).1 i) := by
  induction j with
  | zero => exact fun _ _ => measurable_const
  | succ j ih =>
    intro i hi
    by_cases hj : j < n
    · simp only [run, dite_eq_left hj, step, write, appendSample,
        Function.comp_apply, summary, run_data]
      by_cases he : i = ⟨j,hj⟩
      · subst i
        simp only [Function.update_self]
        exact (hf _).comp (((Measurable.of_eval fun k =>
          ih _ (hC _ hi k.prop)).prodMk (hz _ hi)).prodMk (hu _ hi))
      simp only [Function.update_of_ne he]
      exact ih _ hi
    simp only [run, dite_eq_right hj]
    exact ih _ hi

end Szemeredi.Seeds.Diagram
