module
public import Revision.XELines

/-! Coincidence of the continuation sets is preserved by every diagonal Ellis action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} (u : I → ℤ)
omit [CompactSpace X] [Fact (Distal T)] in
theorem change_base (p : E T) {x : X} {z : I → X} (hz : z ∈ tail (lines T u) x) :
    p.val ∘ z ∈ tail (lines T u) (p.val x) :=
  on_diagonal T u p (x,z) hz

theorem equal_tails (p : E T) {x y : X}
    (h : tail (lines T u) x = tail (lines T u) y) :
    tail (lines T u) (p.val x) = tail (lines T u) (p.val y) := by
  have hh (x y : X) (he : tail (lines T u) x = tail (lines T u) y) :
      tail (lines T u) (p.val x) ⊆ tail (lines T u) (p.val y) := by
    intro z hz
    have h' := change_base u p⁻¹ hz
    change (p⁻¹).val ∘ z ∈ tail (lines T u) ((p⁻¹*p).val x) at h'
    rw [inv_mul_cancel] at h'
    have hy : (p⁻¹).val ∘ z ∈ tail (lines T u) y := he ▸ (show _ ∈ tail (lines T u) x from h')
    have h'' := change_base u p hy
    change (p*p⁻¹).val ∘ z ∈ _ at h''
    rw [mul_inv_cancel] at h''
    exact h''
  exact Set.Subset.antisymm (hh _ _ h) (hh _ _ h.symm)

def context (hm : T.Minimal) : Kin T where
  r x y := tail (lines T u) x = tail (lines T u) y
  eqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  closed := closed_same hm isClosed_closure (fun p x z => on_diagonal T u p (x,z))
  keep i _ _ h := equal_tails u (Hull.step T i) h


end Katznelson.Progression
end
