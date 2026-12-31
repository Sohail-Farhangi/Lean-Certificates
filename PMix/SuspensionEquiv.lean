module

public import PMix.SuspensionDrawing

/-! # Changing the space used to realize the suspension -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set
variable {A X : Type*} {R : RoofMap A}

def realize (E : R.Phase ≃ X) : Drawing R X where
  draw p := E (R.project p)
  bij := by
    refine ⟨fun _ _ ↦ mem_univ _,?_,?_⟩
    · intro p hp q hq h
      have ht : E (R.project (⟨p,hp⟩ : R.Phase).val) = E (R.project (⟨q,hq⟩ : R.Phase).val) := h
      rw [R.project_val,R.project_val] at ht
      exact congrArg Subtype.val (E.injective ht)
    intro y _
    refine ⟨(E.symm y).val,(E.symm y).property,?_⟩
    exact (congrArg E (R.project_val (E.symm y))).trans (E.apply_symm_apply y)

theorem realize_coord (E : R.Phase ≃ X) (p : R.Phase) :
    (realize E).coord p = E p := congrArg E (R.project_val p)

theorem realize_put (E : R.Phase ≃ X) (p : R.Phase) :
    (realize E).put p.val.1 p.val.2 = E p := by
  change (realize E).coord (R.project p.val) = _
  rw [R.project_val,realize_coord]

end PMix.RoofMap
