module
public import Revision.XWBox

/-! Simultaneous modular progressions survive postcomposition by independently chosen centered polynomial maps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open Degree _root_.Katznelson.Lifting.Averaging.Positive
open _root_.Katznelson.Lifting.Averaging.RationalPart

theorem compose {F : List Poly} (h : JointRoot F) {I : Type} (p : I → Poly)
    (hp : ∀ i, p i ∈ F) (q : I → Poly) (hq : ∀ i, (q i).eval 0 = 0) :
    Across (values (fun i => (q i).comp (p i))) := by
  intro m hm
  obtain ⟨b,hb⟩ := multiple h (d:=m) (by omega)
  refine ⟨b,fun n i => ?_⟩
  have hh := hb (p i) (hp i) n
  rw [along_eval,mul_comm,add_comm] at hh
  have hu := Polynomial.sub_dvd_eval_sub ((p i).eval (b+n*m)) 0 (q i)
  rw [hq,sub_zero,sub_zero] at hu
  rw [values,Polynomial.eval_comp]
  exact hh.trans hu


end Katznelson.Lifting.Averaging.Phase
end
