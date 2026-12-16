module
public import Katznelson.ShearTopology
public import Katznelson.Jet

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}

def Whole (x : V k) := ∀ j, (↑(x j) : UnitAddCircle) = 0

theorem scale_one (x : V k) : Whole (A 1 x) ↔ Whole x := by
  rw [A_one]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := i
    induction j with
    | zero => simpa [shear] using h ⟨0,hj⟩
    | succ j ih =>
      have hh := h ⟨j+1,hj⟩
      simpa [shear,AddCircle.coe_add,ih (by omega)] using hh
  intro hx j
  rw [shear]
  split
  · rw [AddCircle.coe_add,hx j,hx _,add_zero]
  · rw [add_zero]; exact hx j

theorem scale (m : ℤ) (x : V k) : Whole (A m x) ↔ Whole x := by
  induction m using Int.induction_on with
  | zero => rw [A_zero]
  | succ n ih => rw [add_comm,A_add,scale_one,ih]
  | pred n ih =>
    rw [← scale_one,← A_add,show 1+(-(n:ℤ)-1) = -(n:ℤ) by ring,ih]

def lattice (k : ℕ) : Subgroup (G k) where
  carrier := {x | Whole x.v}
  one_mem' := by intro j; simp
  mul_mem' := by
    intro x y hx hy j
    have hh := (scale x.t y.v).mpr hy j
    rw [mul_v,Pi.add_apply,AddCircle.coe_add,hx j,hh,add_zero]
  inv_mem' := by
    intro x hx j
    have hh := (scale (-x.t) x.v).mpr hx j
    rw [inv_v,Pi.neg_apply,AddCircle.coe_neg,hh,neg_zero]

theorem equivalent (x y : G k) :
    (x : G k ⧸ lattice k) = y ↔
      (fun j => (↑(x.v j) : UnitAddCircle)) = (fun j => (↑(y.v j) : UnitAddCircle)) := by
  rw [QuotientGroup.eq]
  change Whole (x⁻¹*y).v ↔ _
  rw [mul_v,inv_v,inv_t,← map_neg,← map_add,scale]
  simp only [Whole,Pi.add_apply,Pi.neg_apply,AddCircle.coe_add,AddCircle.coe_neg,
    funext_iff]
  exact forall_congr' fun j => by rw [neg_add_eq_sub,sub_eq_zero,eq_comm]

end Katznelson.Steps.Skew
end
