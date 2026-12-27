module
public import Revision.XBJoint

/-! A filter of substitutions annihilating every requested coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {B : Type} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [CompactSpace B] {g : R} {p : R → B} {d : ℕ}

theorem simultaneous_near (hp : Additive.Fits d p) (h0 : p 0 = 0)
    (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    (D : Finset R) (V : Set B) (hv : V ∈ 𝓝 0) :
    ∃ b : R, ∀ q ∈ D, g ∣ q → p (q.comp (Additive.param g b)) ∈ V := by
  classical
  let W := D.filter (fun q => g ∣ q)
  let C : Set (W → B) := {x | ∀ i, x i ∈ V}
  have hc : C ∈ 𝓝 (0 : W → B) := by
    change ∀ᶠ x : W → B in 𝓝 0, ∀ i, x i ∈ V
    refine eventually_all.mpr (fun i => ?_)
    exact (continuous_apply i).continuousAt hv
  have hj := Additive.joint_return hp h0 hg hs (fun i : W => i.val)
    (fun i => (Finset.mem_filter.mp i.property).2)
  obtain ⟨_,hc',b,rfl⟩ := mem_closure_iff_nhds.mp hj C hc
  exact ⟨b,fun q hq he => hc' ⟨q,Finset.mem_filter.mpr ⟨hq,he⟩⟩⟩


end Katznelson.Layers
end
