module

public import PMix.SuspensionMotion

/-! # Realization of a suspension on a prescribed space of tiles -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set
variable {A X : Type*} {R : RoofMap A}

/-- Only the values on the strip matter. -/
structure Drawing (R : RoofMap A) (X : Type*) where
  draw : A × ℝ → X
  bij : BijOn draw R.strip univ

namespace Drawing
variable (D : Drawing R X)

def coord : R.Phase ≃ X := Equiv.ofBijective (fun p ↦ D.draw p.val)
  ⟨fun p q h ↦ Subtype.ext (D.bij.injOn p.property q.property h),
    fun x ↦ by
      obtain ⟨p,hp,h⟩ := D.bij.surjOn (mem_univ x)
      exact ⟨⟨p,hp⟩,h⟩⟩

def put (a : A) (u : ℝ) := D.coord (R.project (a,u))

theorem inside {a : A} {u : ℝ} (h : u ∈ Ico 0 (R.roof a)) :
    D.put a u = D.draw (a,u) := by
  exact congrArg D.coord (R.project_val (⟨(a,u),h⟩ : R.Phase))

theorem cross (a : A) (u : ℝ) : D.put a (R.roof a + u) = D.put (R.base a) u := by
  have h : (R.deck ^ (1:ℤ)) (a,R.roof a + u) = (R.base a,u) := by
    rw [zpow_one]
    exact Prod.ext rfl (add_sub_cancel_left _ _)
  exact congrArg D.coord (by rw [← h,R.project_shift])

def flow : Sectors.Motion X where
  move s := (D.coord.symm.trans (R.move s)).trans D.coord
  zero x := by
    change D.coord (R.advance 0 (D.coord.symm x)) = x
    rw [R.advance_zero,Equiv.apply_symm_apply]
  add s t x := by
    change D.coord (R.advance (s+t) (D.coord.symm x)) =
      D.coord (R.advance t (D.coord.symm (D.coord (R.advance s (D.coord.symm x)))))
    rw [R.advance_add,Equiv.symm_apply_apply]

theorem on_put (a : A) (u s : ℝ) : D.flow.move s (D.put a u) = D.put a (u+s) := by
  change D.coord (R.advance s (D.coord.symm (D.coord (R.project (a,u))))) = _
  rw [Equiv.symm_apply_apply,R.advance_project]
  rfl

end Drawing
end PMix.RoofMap
