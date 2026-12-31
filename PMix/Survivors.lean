module

public import PMix.WindowLaw
public import PMix.PathLaw

/-! # A probability law supported on simultaneous survivors -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace PMix.Tree.Avoidance

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (D : Avoidance A)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
def survivors : Set (ℕ → A) := {ω | ∀ n, D.Safe (word ω n)}

theorem ae_safe (P : UnitFlow D.capacity) : ∀ᵐ ω ∂P.law, ω ∈ D.survivors := by
  filter_upwards [P.ae_positive] with ω hω n
  by_contra hn
  have h := hω n
  simp [capacity, hn] at h

/-- The bound (cap) in §6.4. E.g. use E = exp ξ. -/
theorem exists_surviving_law
    (hD : ∀ w, (∑ a : A, D.W (w ++ [a])) = D.W w)
    {E : ℝ} (hE : 0 ≤ E) (p : ℕ → ℝ)
    (hp : ∀ N, ∑ l ∈ Finset.range (N+1), E^(l+1) * p l ≤ E - 1)
    (hcond : ∀ w : List A, ∀ l, D.future w.length w (l+1) ≤ p l * D.W w) :
    ∃ ν : Measure (ℕ → A), IsProbabilityMeasure ν ∧
      (∀ᵐ ω ∂ν, ω ∈ D.survivors) ∧
      ∀ w, ν (cyl w) ≤ ENNReal.ofReal (E^w.length * D.W w) := by
  let P := (D.inflate E hE).unitFlow (D.budget_of_conditional hD hE p hp hcond)
  refine ⟨P.law, inferInstance, (D.inflate E hE).ae_safe P, fun w ↦ ?_⟩
  refine (P.law_cyl_le w).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [capacity]
  split
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hE _) (D.nonneg w)

end PMix.Tree.Avoidance
