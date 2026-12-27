module
public import Revision.AJExpand
public import Revision.AComplexFactor

/-! If one family is characteristic and the corresponding path coordinates lie in a joint distal factor, all tests are controlled. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process} {V : Times}

theorem handles_all {K : Signal Z → Prop} (hv : Windows V) {J : Law Z} (h : Moments J)
    (hc : Characteristic K)
    (hk : ∀ v, Retained K v → J.plane.CP.Handles V (J.cyl v).vec) :
    J.plane.CP.Detects V := by
  intro x hx
  apply (J.plane.CP.mem x).mpr
  apply sub_eq_zero.mp
  apply J.total
  intro w
  obtain ⟨v,hv',he⟩ := reduce w
  have hh : (J.cyl v).vec = (J.cyl w).vec := by
    apply Lp.ext
    refine (J.cyl_ae v).trans ((J.equal_reads h ?_).trans (J.cyl_ae w).symm)
    intro t
    unfold Word.x; congr 1
    exact Signal.ext (he t)
  have ha := processed hv h hc hk v hv' [] (by simp [Retained]) (by simp [Apart])
  rw [List.append_nil,hh] at ha
  exact ha x hx

def Realized (J : Law Z) (K : Signal Z → Prop) :=
  ∃ Q : Plane, Joint Q ∧ ∃ q : QuotientMap J.plane Q,
    ∀ w, Retained K w → ∃ f : Q.HC, (J.cyl w).vec = q.copyC f

theorem control (hv : Windows V) {J : Law Z} (h : Moments J)
    {K : Signal Z → Prop} (hc : Characteristic K) (hk : Realized J K) : Controls V Z := by
  obtain ⟨Q,hQ,q,hq⟩ := hk
  refine ⟨J,h,handles_all hv h hc ?_⟩
  intro v hv'
  obtain ⟨f,hf⟩ := hq v hv'
  rw [hf]
  exact q.handles hv hQ f
end Joining

end Katznelson.Lifting.Averaging
end
