module
public import Katznelson.Deform
public import Katznelson.Character
public import Mathlib.Topology.UnitInterval

/-! Two based maps of the circle homotopic to the identity, with
disjoint regions of activity. The norm performs the pinching. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere

def lhs (t : ℝ) (u : Torus) := u + ((t * ‖u‖ : ℝ) : Torus)
def rhs (t : ℝ) (u : Torus) := u - ((t * ‖u‖ : ℝ) : Torus)

@[simp] theorem lhs_zero (u : Torus) : lhs 0 u = u := by simp [lhs]
@[simp] theorem rhs_zero (u : Torus) : rhs 0 u = u := by simp [rhs]

variable {X : Type} [TopologicalSpace X] {t : X → ℝ} {u : X → Torus}
theorem cont_lhs (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => lhs (t x) (u x)) :=
  hu.add ((AddCircle.continuous_mk' 1).comp (ht.mul hu.norm))

theorem cont_rhs (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => rhs (t x) (u x)) :=
  hu.sub ((AddCircle.continuous_mk' 1).comp (ht.mul hu.norm))

theorem pinch (u : Torus) : lhs 1 u = 0 ∨ rhs 1 u = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  simp only [lhs,rhs,one_mul,AddCircle.norm_eq,inv_one,mul_one]
  rcases le_total 0 (x-(round x:ℝ)) with h|h
  · exact Or.inr (by rw [abs_of_nonneg h,torus_sub_integer,sub_self])
  · exact Or.inl (by rw [abs_of_nonpos h,AddCircle.coe_neg,torus_sub_integer,add_neg_cancel])

abbrev Params := unitInterval × Torus × Torus

def Seam (x y : Params) : Prop :=
  x.1 = y.1 ∧ (x.1 ≠ 1 → x.2.1 = y.2.1) ∧ (x.1 ≠ 0 → x.2.2 = y.2.2)

end Katznelson.Sphere
end
