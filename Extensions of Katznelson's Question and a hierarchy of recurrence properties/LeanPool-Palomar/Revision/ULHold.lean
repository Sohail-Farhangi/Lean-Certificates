module
public import Revision.ULRel

/-! The needed notion of convergence of cosets and its elementary product rule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    (P : Pack A K)

def Fixes (p : Ultra) (x : Array A K) :=
  ∀ U ∈ 𝓝 x, ∀ᶠ t in baseF p, ∃ z ∈ U, Rel P z (twist A t x)

theorem fix_of_lim {p : Ultra} {x : Array A K}
    (h : Tendsto (fun t => twist A t x) (baseF p) (𝓝 x)) : Fixes P p x := by
  intro U hu
  exact (h.eventually (eventually_mem_set.mpr hu)).mono fun _ h' => ⟨_,h',refl _ _⟩

theorem fix_of_event {p : Ultra} {x : Array A K}
    (h : ∀ᶠ t in baseF p, Rel P (twist A t x) x) : Fixes P p x :=
  fun _ hu => h.mono fun _ h' => ⟨x,mem_of_mem_nhds hu,h'.symm⟩

theorem fix_of_rel {p : Ultra} {x y : Array A K} [IsTopologicalGroup K]
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    (hxy : Rel P x y) (h : Fixes P p y) : Fixes P p x := by
  intro U hu
  have hh : U ∈ 𝓝 (x*y⁻¹*y) := by rwa [inv_mul_cancel_right]
  filter_upwards [ht,h _ ((continuous_const.mul continuous_id).continuousAt hh)]
    with t hc ⟨z,hz,he⟩
  have eq : Rel P (x*y⁻¹*z) z := by
    unfold Rel
    rw [mul_inv_cancel_right]
    exact hxy
  exact ⟨_,hz,(eq.trans he).trans (hxy.shifted hc).symm⟩

theorem fix_prod {p : Ultra} {x y : Array A K} [IsTopologicalGroup K]
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    (hx : x ∈ L P) (h : Fixes P p x) (h' : Fixes P p y) :
    Fixes P p (x*y) := by
  intro U hu
  obtain ⟨V,hv,W,hw,he⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.continuousAt (x:=(x,y)) hu)
  filter_upwards [ht,h V hv,h' W hw] with t hc ⟨z,hz,hz'⟩ ⟨w,hw',hw''⟩
  refine ⟨z*w,he (a:=(z,w)) ⟨hz,hw'⟩,?_⟩
  have hm : twist A t x ∈ L P := moved P hx hc
  change z*w*(twist A t x * twist A t y)⁻¹ ∈ P.H
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
    P.H.mul_mem (show z*(twist A t x)⁻¹ ∈ P.H from hz')
      (hm.1 _ (show w*(twist A t y)⁻¹ ∈ P.H from hw''))


end Stability

end RegisterAction

end Katznelson.Lifting
end
