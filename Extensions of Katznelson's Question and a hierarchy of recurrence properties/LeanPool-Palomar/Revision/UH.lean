module
public import Revision.UCos
public import Revision.USub

/-! The subgroup H and its invariance under shifts and constants. -/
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

variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)
variable [CompactSpace K] [T2Space K] [IsTopologicalGroup K] [SecondCountableTopology K]


def H : Subgroup (Array A K) :=
  let h := compact_group_of_mul (α.layer_closed A C 1)
    (α.layer_live A C 1) (α.layer_left A C 1)
  { carrier := α.layer A C 1
    mul_mem' := fun ha hb => α.layer_left A C 1 ⟨_,ha,_,hb,rfl⟩
    one_mem' := h.1
    inv_mem' := h.2 _ }

theorem h_closed : IsClosed (α.H A C : Set (Array A K)) :=
  α.layer_closed A C 1

theorem h_steady : Steady A (α.H A C : Set (Array A K)) :=
  steady_turn A _ (α.steady A _)

theorem h_const (k : K) : (fun _ => k) ∈ α.H A C := by
  have h : (1 : Array A K) ∈ α.layer A C 1 := (α.H A C).one_mem
  let f : Array A K → Array A K := fun x a => x a * k
  have hf : Continuous f := continuous_pi fun a => (continuous_apply a).mul continuous_const
  have he : (fun _ : A.Row => k) = f 1 := by ext1; simp [f]
  change (fun _ => k) ∈ α.layer A C 1
  rw [he]
  intro U hu
  filter_upwards [h _ (hf.continuousAt hu)] with t ⟨_,⟨x,hx,rfl⟩,ht⟩
  exact ⟨_,⟨_,α.const_right A hx k,rfl⟩,ht⟩

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
