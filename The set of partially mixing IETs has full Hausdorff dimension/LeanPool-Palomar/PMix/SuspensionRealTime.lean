module

public import PMix.SuspensionEquiv
public import PMix.SuspensionMeas

/-! # Time maps of a realized suspension -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
variable {X A : Type*} {R : RoofMap A}

theorem realize_time (E : R.Phase ≃ X) (s : ℝ) (p : X) :
    (realize E).flow.move s p = E (R.move s (E.symm p)) := by
  have he : (realize E).coord = E := Equiv.ext (realize_coord E)
  change (realize E).coord (R.move s ((realize E).coord.symm p)) = _
  rw [he]

theorem realize_meas [MeasurableSpace X] [MeasurableSpace A] (E : R.Phase ≃ X)
    (h : R.Regular) (hm : Measurable E) (hi : Measurable E.symm) (s : ℝ) :
    Measurable ((realize E).flow.move s) := by
  rw [show ⇑((realize E).flow.move s) = E ∘ R.move s ∘ E.symm from funext (realize_time E s)]
  exact hm.comp ((h.move s).comp hi)

end PMix.RoofMap
