module
public import Revision.UGlue
public import Revision.UTwo
public import Revision.UShift
public import Revision.UAttain
public import Revision.UCorner

/-! Equation (16.3), including the conjugation needed for noncommuting multipliers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable [IsTopologicalGroup K]
theorem fundamental {p q : Ultra} (hp : baseF p ≤ around) (hq : baseF q ≤ around) :
    α.Attain A p * turn A p (α.Attain A q) ⊆ α.Attain A (p+q) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ B hb F hf U hu
  obtain ⟨H,V,W,hH,hV,hW,g⟩ := gate_product A x y hu
  have hc : Continuous (fun z : Array A K => twistBy A (x 0) (normalize A z)) :=
    continuous_pi fun a => (continuous_const.mul
      ((continuous_apply a).comp (normalize_cont A))).mul continuous_const
  rw [Ultrafilter.eventually_add]
  filter_upwards [A.step.filter_mono hp,hx B hb F hf V hV,hy _ (hc.continuousAt (eventually_eventually_nhds.mpr hW))]
    with t he ⟨D,hd,ht⟩ ⟨_,⟨z,hz,rfl⟩,hw⟩
  have h' : twist A t ⁻¹' W ∈ 𝓝 (normalize A (fun a => x 0 * z a)) := by
    apply (twist_cont A t).continuousAt
    rw [conj_twist]
    exact hw
  have h := α.const_left A hz (x 0) D hd _ ((hf.union hH).image (A.move t)) _ h'
  filter_upwards [he.filter_mono hq,h] with s he' hs
  exact α.two A g he' ht hs

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
