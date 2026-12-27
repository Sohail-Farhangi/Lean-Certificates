module
public import Revision.JRelation

/-! The invariant cost is independent of representatives. -/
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

structure Device (A : Kin T) where
  o : X
  cost : Cost (Torso (A.loops o))
  vanish : ∀ k : A.loops o, k.val.val o = o → cost.w (core (A.loops o) k) = 0
  detects : ∃ k : A.loops o, 0 < cost.w (core (A.loops o) k)

theorem device (h : T.Minimal) {x y : X} (hr : A.r x y) (hne : x ≠ y) :
    Nonempty A.Device := by
  obtain ⟨p,hp⟩ := ellis_onto h x y
  change p.val x = y at hp
  have hk : ∃ k : A.loops x, k.val.val x ≠ x :=
    ⟨⟨p,show A.r x (p.val x) by rw [hp]; exact hr⟩,by change p.val x ≠ x; rwa [hp,ne_comm]⟩
  obtain ⟨q,hq,ht⟩ := detects _ _ hk
  exact ⟨x,q,hq,ht⟩

namespace Device
variable {A} (D : A.Device)
def weight (k : A.loops D.o) := D.cost.w (core _ k)

theorem compare (p q u v : E T) (h : A.r (p.val D.o) (q.val D.o))
    (hu : p.val D.o = u.val D.o) (hv : q.val D.o = v.val D.o)
    (h' : A.r (u.val D.o) (v.val D.o)) :
    D.weight ⟨p⁻¹*q,(A.loop_iff _ _ _).mpr h⟩ =
    D.weight ⟨u⁻¹*v,(A.loop_iff _ _ _).mpr h'⟩ := by
  let a : A.loops D.o := ⟨p⁻¹*u,(A.loop_iff _ _ _).mpr (hu ▸ A.eqv.refl _)⟩
  let b : A.loops D.o := ⟨q⁻¹*v,(A.loop_iff _ _ _).mpr (hv ▸ A.eqv.refl _)⟩
  have ha := D.vanish a (by
    change (p⁻¹).val (u.val D.o) = D.o
    rw [← hu]
    exact congrFun (congrArg E.val (inv_mul_cancel p)) _)
  have hb := D.vanish b (by
    change (q⁻¹).val (v.val D.o) = D.o
    rw [← hv]
    exact congrFun (congrArg E.val (inv_mul_cancel q)) _)
  let k : A.loops D.o := ⟨p⁻¹*q,(A.loop_iff _ _ _).mpr h⟩
  have he : (⟨u⁻¹*v,(A.loop_iff _ _ _).mpr h'⟩ : A.loops D.o) = a⁻¹*k*b := by
    apply Subtype.ext
    change u⁻¹*v = (p⁻¹*u)⁻¹*(p⁻¹*q)*(q⁻¹*v)
    group
  rw [he,weight,weight,map_mul,map_mul,map_inv,D.cost.sides ha hb]

end Device

end Kin

end Katznelson.Hull
end
