module
public import Revision.UWJoin

/-! The image with its subspace metric is a genuine compact group, and the observations detect all identity neighborhoods. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

namespace Test
variable {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    (p : Test K)

@[instance_reducible] def grp : Group (↥(MonoidHom.mrange p.rep)) where
  __ := (inferInstance : Monoid (↥(MonoidHom.mrange p.rep)))
  inv y := p.rep.mrangeRestrict ((p.rep.mrangeRestrict_surjective y).choose)⁻¹
  inv_mul_cancel y := by
    let x := (p.rep.mrangeRestrict_surjective y).choose
    have h : p.rep.mrangeRestrict x = y := (p.rep.mrangeRestrict_surjective y).choose_spec
    change p.rep.mrangeRestrict x⁻¹ * y = 1
    conv => lhs; rhs; rw [← h]
    rw [← map_mul,inv_mul_cancel,map_one]

def probe : Probe K := by
  let _ : Group (↥(MonoidHom.mrange p.rep)) := p.grp
  let q := p.rep.mrangeRestrict
  have hc : Continuous q := p.cont.subtype_mk _
  have ho : Surjective q := p.rep.mrangeRestrict_surjective
  let _ : CompactSpace (↥(MonoidHom.mrange p.rep)) := ho.compactSpace hc
  let _ : IsTopologicalGroup (↥(MonoidHom.mrange p.rep)) := by
    refine { continuous_mul := continuous_mul, continuous_inv := ?_ }
    rw [(hc.isClosedMap.isQuotientMap hc ho).continuous_iff]
    simpa only [Function.comp_def,map_inv] using! hc.comp continuous_inv
  let ρ : Expressions.Curves.Model (↥(MonoidHom.mrange p.rep)) p.E :=
    ⟨(MonoidHom.mrange p.rep).subtype,continuous_subtype_val,Subtype.val_injective,fun y => by
      obtain ⟨g,rfl⟩ := ho y
      exact p.unitary g⟩
  exact ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,p.E,inferInstance,
    inferInstance,inferInstance,ρ,q,hc,ho⟩

end Test

theorem peter_weyl (K : Type) [Group K] [MetricSpace K] [CompactSpace K]
    [IsTopologicalGroup K] : Probed K := by
  intro V hv
  obtain ⟨p,hp⟩ := narrow (interior_mem_nhds.mpr hv)
  refine ⟨p.probe,(p.probe.q '' (interior V)ᶜ)ᶜ,?_,?_⟩
  · have h := (p.probe.cont.isClosedMap (interior V)ᶜ isOpen_interior.isClosed_compl).isOpen_compl
    apply h.mem_nhds
    rintro ⟨g,hg,he⟩
    change p.rep.mrangeRestrict g = 1 at he
    exact hg (hp g (congrArg Subtype.val he))
  intro g hg
  apply interior_subset
  by_contra hn
  exact hg ⟨g,hn,rfl⟩


end Spectral

end Katznelson.Lifting
end
