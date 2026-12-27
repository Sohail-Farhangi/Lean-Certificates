module
public import Revision.XQTail

/-! The progression times can be taken arbitrarily far out in the positive half line. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} [Fintype I] {u : I → ℤ}

theorem late (hu : Injective u) {V : I → Set X} (hv : ∀ i, IsOpen (V i))
    {x : X} (hx : ∀ i, ∃ y ∈ V i, Agree T Set.univ x y) (l : ℤ) :
    ∃ n : ℤ, l ≤ n ∧ ∃ z : X, ∀ i, T (u i*n) z ∈ V i := by
  obtain ⟨n,z,hz⟩ := aps hu hv hx
  let W (i : I) := {f : I → E T | (f i).val (T (u i*n) z) ∈ V i}
  have hw (i : I) : IsOpen (W i) :=
    (hv i).preimage ((ellis_eval T (T (u i*n) z)).comp (continuous_apply i))
  obtain ⟨_,hw,⟨m,hm,rfl⟩⟩ := mem_closure_iff.mp (back_gear u T (l-n))
    (⋂ i, W i) (isOpen_iInter_of_finite hw) (Set.mem_iInter.mpr hz)
  refine ⟨m+n,sub_le_iff_le_add.mp hm,z,fun i => ?_⟩
  rw [mul_add,T.add]
  exact Set.mem_iInter.mp hw i


end Katznelson.Progression
end
