module
public import Revision.JBelow

/-! Every evaluation of the Ellis group of a minimal distal system is an open map. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

theorem open_eval (hm : T.Minimal) (x : X) : IsOpenMap fun p : E T => p.val x := by
  intro U hu
  have hc := ellis_eval T x
  have hq := hc.isClosedMap.isQuotientMap hc (ellis_onto hm x)
  rw [← hq.isOpen_preimage]
  have he : (fun p : E T => p.val x) ⁻¹' ((fun p : E T => p.val x) '' U) =
      ⋃ q : E T, ⋃ _ : q.val x = x, (fun p : E T => p*q) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
    constructor
    · rintro ⟨r,hr,h⟩
      refine ⟨p⁻¹*r,?_,by rwa [mul_inv_cancel_left]⟩
      have hx : (p⁻¹*p).val x = x := by rw [inv_mul_cancel]; rfl
      change (p⁻¹).val (r.val x) = x
      rw [h]; exact hx
    rintro ⟨q,hq,hp⟩
    exact ⟨_,hp,congrArg p.val hq⟩
  rw [he]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => hu.preimage (Hull.right T q)


end Katznelson.Progression
end
