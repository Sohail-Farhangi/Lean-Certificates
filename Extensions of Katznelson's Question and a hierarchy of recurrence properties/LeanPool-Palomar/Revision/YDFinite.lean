module
public import Revision.YDExtend

/-! A uniform polynomial van der Waerden theorem in the additive polynomial lattice. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
theorem finite_vdw (F : Set Poly) (hf : F.Finite) : Uniform F := by
  refine induction_on (P:=Uniform) ?_ ?_ F hf
  · intro S _ h κ _
    refine ⟨{0},{1},Set.finite_singleton _,Set.finite_singleton _,
      fun _ => ⟨_,rfl,_,rfl,by decide,fun p hp => ?_⟩⟩
    rw [d_const _ (h p hp),add_zero]
  intro S hs b ih κ _
  have hh (m : ℕ) : Ball S κ m := by
    induction m with
    | zero => exact start
    | succ m hm => exact extend hs ih hm
  obtain ⟨D,N,hd,hn,h⟩ := hh (Fintype.card κ+1)
  refine ⟨D,N,hd,hn,fun c => ?_⟩
  obtain ⟨x,hx,hx'⟩ := h c
  refine ⟨x,hx,?_⟩
  rcases hx' with he | ⟨s,he,_⟩
  · exact he
  have := Finset.card_le_univ s
  omega

end Katznelson.Lifting.Averaging.FinitePattern
end
