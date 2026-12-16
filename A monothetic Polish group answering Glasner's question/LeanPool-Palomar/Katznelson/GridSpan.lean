module
public import Katznelson.FiniteInput

/-! Lift a phase to a real representative. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
theorem lift (t : Torus) : ∃ x : ℝ, (x:Torus) = t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) t
  exact ⟨x,rfl⟩

end Katznelson.Spacer
end
