module

public import PCoeff.TraverseStarts

/-! # Unweighted loss equals the missing set in either convention -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem works_eq (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ f) :
    works p x f = (· + max s 0) ⁻¹' good p x f s :=
  Set.ext fun _ ↦ works_iff hp hx hs

theorem measurable_works (hp : p.Valid) (hx : ∀ i, 0 < x i) (f : Fin k → ℝ) :
    MeasurableSet (works p x f) := by
  rw [works_eq hp hx rfl]
  exact (meas_good ..).preimage (measurable_id.add_const _)

theorem fails_meas (hp : p.Valid) (hx : ∀ i, 0 < x i) (f : Fin k → ℝ) :
    MeasurableSet (fails p x f) := measurableSet_Ico.diff (measurable_works hp hx f)

theorem finite_base (x : Fin k → ℝ) : volume (base x) ≠ ∞ := by simp [base]

theorem missed_eq (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ f) :
    missed p x f = share (good p x f s)ᶜ (base x) := by
  have h : works p x f ⊆ base x := by
    rintro t ⟨b,hb⟩
    exact (start_end hp hx hb).1
  have ht : good p x f s ⊆ base x := fun _ ht ↦ good_base ht
  rw [missed,fails,share,Set.inter_comm,← Set.sdiff_eq,
    measureReal_sdiff h (measurable_works hp hx f) (finite_base x),
    measureReal_sdiff ht (meas_good ..) (finite_base x),works_eq hp hx hs,
    measureReal_def,measureReal_def,measure_preimage_add_right]
  rfl

end Traverse
end PMix.Fixed
