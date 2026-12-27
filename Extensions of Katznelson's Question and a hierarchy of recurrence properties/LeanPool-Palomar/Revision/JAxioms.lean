module
public import Revision.JPrice

/-! Symmetry and the triangle inequality follow from inversion and multiplication of loops. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

namespace Device
variable {A} (D : A.Device)

theorem self (p : E T) : D.price p p = 0 := by
  rw [price,dite_eq_left (A.eqv.refl _),weight]
  rw [show (⟨p⁻¹*p,(A.loop_iff D.o p p).mpr (A.eqv.refl _)⟩ : A.loops D.o) = 1 from
    Subtype.ext (inv_mul_cancel _),map_one,D.cost.unit]

theorem symm (p q : E T) (h : A.r (p.val D.o) (q.val D.o)) : D.price p q = D.price q p := by
  rw [price,price,dite_eq_left h,dite_eq_left (A.eqv.symm h)]
  let k : A.loops D.o := ⟨p⁻¹*q,(A.loop_iff _ _ _).mpr h⟩
  have hi : (⟨q⁻¹*p,(A.loop_iff _ _ _).mpr (A.eqv.symm h)⟩ : A.loops D.o) = k⁻¹ := by
    apply Subtype.ext
    change q⁻¹*p = (p⁻¹*q)⁻¹
    group
  rw [hi,weight,weight,map_inv,D.cost.inv]

theorem tri (p q r : E T) (h : A.r (p.val D.o) (q.val D.o))
    (g : A.r (q.val D.o) (r.val D.o)) : D.price p r ≤ D.price p q + D.price q r := by
  rw [price,price,price,dite_eq_left (A.eqv.trans h g),dite_eq_left h,dite_eq_left g]
  let k : A.loops D.o := ⟨p⁻¹*q,(A.loop_iff _ _ _).mpr h⟩
  let l : A.loops D.o := ⟨q⁻¹*r,(A.loop_iff _ _ _).mpr g⟩
  have hi : (⟨p⁻¹*r,(A.loop_iff _ _ _).mpr (A.eqv.trans h g)⟩ : A.loops D.o) = k*l := by
    apply Subtype.ext
    change p⁻¹*r = (p⁻¹*q)*(q⁻¹*r)
    group
  rw [hi,weight,map_mul]
  exact D.cost.mul _ _

end Device

end Kin

end Katznelson.Hull
end
