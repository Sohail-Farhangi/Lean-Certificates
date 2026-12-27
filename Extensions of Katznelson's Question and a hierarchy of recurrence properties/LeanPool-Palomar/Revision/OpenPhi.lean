module
public import Revision.Veil
public import Revision.Cyclic

/-! Openness of the difference projection and the image of a closed subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [RightCont G]

theorem phi_open : IsOpenMap (φ (G:=G)) := by
  intro A hA
  rw [← phi_quot.isOpen_preimage, isOpen_iff_mem_nhds]
  rintro ⟨x,y⟩ ⟨⟨u,v⟩,huv,h⟩
  have he : u⁻¹*v = x⁻¹*y := tag.injective h
  have hn : {a : G | (a*x,a*y) ∈ A}.Nonempty := by
    refine ⟨u*x⁻¹,?_⟩
    change (_,_) ∈ A
    rwa [inv_mul_cancel_right,mul_assoc,← he,mul_inv_cancel_left]
  obtain ⟨a,hc,ha⟩ := RightCont.many.exists_mem_open
    (hA.preimage ((RightCont.cont x).prodMk (RightCont.cont y))) hn
  have hp : Continuous fun w : G => a*w := hc
  refine Filter.mem_of_superset
    ((hA.preimage ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))).mem_nhds ha) ?_
  rintro ⟨s,t⟩ ht
  exact ⟨(a*s,a*t),ht,by simp [φ,mul_assoc]⟩

def shadow (L : Subgroup G) := L.map (tag (G:=G)).toMonoidHom
instance (L : Subgroup G) : SeparatelyContinuousMul (shadow L) := subSemi _
instance (L : Subgroup G) : ContinuousInv (shadow L) := subInv _
def project (L : Subgroup G) : L →* shadow L where
  toFun x := ⟨tag x.val,⟨_,x.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one tag)
  map_mul' _ _ := Subtype.ext (map_mul tag _ _)

omit [TopologicalSpace G] [RightCont G] in
theorem proj_surj (L : Subgroup G) : Surjective (project L) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

omit [RightCont G] in
theorem proj_cont (L : Subgroup G) : Continuous (project L) :=
  (tag_cont.comp continuous_subtype_val).subtype_mk _

end Katznelson.Hull
end
