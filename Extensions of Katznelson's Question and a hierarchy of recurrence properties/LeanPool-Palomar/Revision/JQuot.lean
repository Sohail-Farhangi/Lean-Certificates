module
public import Revision.JRelation

/-! Quotients of minimal distal spaces are open using the Ellis evaluation map. -/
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

def rel : Setoid X := ⟨A.r,A.eqv⟩
abbrev Out := Quotient A.rel
def send (x : X) : A.Out := Quotient.mk _ x
omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem same (x y : X) : A.send x = A.send y ↔ A.r x y := Quotient.eq
omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem onto : Surjective A.send := Quotient.mk''_surjective
omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem quotient : IsQuotientMap A.send := isQuotientMap_quotient_mk'
omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem cont : Continuous A.send := A.quotient.continuous

theorem opens (h : T.Minimal) : IsOpenMap A.send := by
  intro U hu
  rw [← A.quotient.isOpen_preimage]
  by_cases hn : U.Nonempty
  case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨o,_⟩ := hn
  have hc := ellis_eval T o
  have hq := hc.isClosedMap.isQuotientMap hc (ellis_onto h o)
  rw [← hq.isOpen_preimage]
  let F := {x | A.r x o}
  have he : (fun p : E T => p.val o) ⁻¹' (A.send ⁻¹' (A.send '' U)) =
      ⋃ x ∈ F, (fun p : E T => p.val x) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion,A.same]
    constructor
    · rintro ⟨z,hz,he⟩
      have h1 : p.val ((p⁻¹).val z) = z := congrFun (congrArg E.val (mul_inv_cancel p)) z
      refine ⟨(p⁻¹).val z,(A.transport_iff p _ _).mp ?_,by rwa [h1]⟩
      rwa [h1]
    rintro ⟨x,hx,h'⟩
    exact ⟨_,h',A.passes p hx⟩
  rw [he]
  exact isOpen_biUnion fun x _ => hu.preimage (ellis_eval T x)

theorem haus (h : T.Minimal) : T2Space A.Out := by
  rw [t2Space_iff_of_isOpenQuotientMap
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (A.opens h) A.quotient)]
  simp only [A.same]
  exact A.closed

theorem met (h : T.Minimal) : MetrizableSpace A.Out := by
  have := A.haus h
  have := (IsOpenQuotientMap.of_isOpenMap_isQuotientMap
    (A.opens h) A.quotient).secondCountableTopology
  infer_instance

end Kin

end Katznelson.Hull
end
