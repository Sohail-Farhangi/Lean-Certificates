module
public import Revision.JCost
public import Revision.FStep

/-! Closed invariant equivalences on a minimal distal space and their associated Ellis stabilizers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] {T : System X}

structure Kin (T : System X) where
  r : X → X → Prop
  eqv : Equivalence r
  closed : IsClosed {p : X × X | r p.1 p.2}
  keep : ∀ i x y, r x y → r (T i x) (T i y)

namespace Kin
variable (A : Kin T)

theorem passes (p : E T) {x y : X} (h : A.r x y) :
    A.r (p.val x) (p.val y) := by
  refine closure_minimal (s:=Set.range T.run) (t:={f : X → X | A.r (f x) (f y)}) ?_
    (A.closed.preimage (show Continuous (fun f : X → X => (f x,f y)) from
      (continuous_apply x).prodMk (continuous_apply y))) p.mem
  rintro _ ⟨i,rfl⟩
  exact A.keep i _ _ h

variable [CompactSpace X] [Fact (Drive.Distal T)]
theorem transport_iff (p : E T) (x y : X) :
    A.r (p.val x) (p.val y) ↔ A.r x y := by
  refine ⟨fun h => ?_,A.passes _⟩
  have h' : A.r ((p⁻¹*p).val x) ((p⁻¹*p).val y) := A.passes p⁻¹ h
  rw [inv_mul_cancel] at h'
  exact h'

def loops (o : X) : Subgroup (E T) where
  carrier := {p | A.r o (p.val o)}
  one_mem' := A.eqv.refl _
  mul_mem' {p q} hp hq := A.eqv.trans hp (A.passes p hq)
  inv_mem' {p} hp := by
    have h : A.r ((p⁻¹).val o) ((p⁻¹*p).val o) := A.passes p⁻¹ hp
    rw [inv_mul_cancel] at h
    exact A.eqv.symm h

instance (o : X) : CompactSpace (A.loops o) :=
  isCompact_iff_compactSpace.mp (A.closed.preimage (continuous_const.prodMk
    ((continuous_apply o).comp (em T).continuous))).isCompact

theorem loop_iff (o : X) (p q : E T) :
    p⁻¹*q ∈ A.loops o ↔ A.r (p.val o) (q.val o) := by
  have h := A.transport_iff p⁻¹ (p.val o) (q.val o)
  change A.r ((p⁻¹*p).val o) ((p⁻¹*q).val o) ↔ _ at h
  rw [inv_mul_cancel] at h
  exact h

end Kin

theorem ellis_eval (T : System X) (o : X) : Continuous fun p : E T => p.val o :=
  (continuous_apply o).comp (em T).continuous

theorem ellis_onto [CompactSpace X] (h : T.Minimal) (o : X) :
    Surjective fun p : E T => p.val o := by
  intro x
  by_contra hn
  obtain ⟨i,hi⟩ := h o _ (isCompact_range (ellis_eval T o)).isClosed.isOpen_compl ⟨x,hn⟩
  exact hi ⟨Hull.step T i,rfl⟩

end Katznelson.Hull
end
