module
public import Revision.AJCalc
public import Revision.AHandle

/-! Proof of the parameter-shift criterion from a retained family and the characteristic-factor cancellation for single marked terms. -/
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
variable {Z : Process} {J : Law Z} {V : Times}

def Retained (K : Signal Z → Prop) (v : Word Z) :=
  ∀ l ∈ v, 1 < l.1.natDegree → K l.2

def Characteristic (K : Signal Z → Prop) :=
  ∀ a : Signal Z, ∃ c d : Signal Z, K c ∧ Invisible d ∧ ∀ y, a y = c y + d y

theorem processed {K : Signal Z → Prop} (hv : Windows V) (h : Moments J)
    (hc : Characteristic K)
    (hk : ∀ v, Retained K v → J.plane.CP.Handles V (J.cyl v).vec)
    (w : Word Z) (hw : Reduced w) (v : Word Z) (ht : Retained K v)
    (hd : ∀ l ∈ w, Apart l.1 v) :
    J.plane.CP.Handles V (J.cyl (w ++ v)).vec := by
  induction w generalizing v with
  | nil => exact hk v ht
  | cons l w ih =>
    obtain ⟨p,a⟩ := l
    rw [Reduced] at hw
    have next (c : Signal Z) (hc' : 1 < p.natDegree → K c) :
        J.plane.CP.Handles V (J.cyl ((p,c)::(w ++ v))).vec := by
      rw [J.cycle]
      apply ih hw.2
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hc'
        exact ht j hj
      intro j hj l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · rw [flip_degree]; exact hw.1 _ hj
      exact hd j (List.mem_cons_of_mem _ hj) l hl
    rw [List.cons_append]
    by_cases hp : 1 < p.natDegree
    · obtain ⟨c,d,hc',hd',he⟩ := hc a
      rw [J.expand p he]
      apply (next c (fun _ => hc')).add
      apply Powers.Gone.handles hv
      apply J.disappears h hp hd'
      intro l hl
      exact (List.mem_append.mp hl).elim (hw.1 l) (hd _ List.mem_cons_self l)
    exact next a (fun hx => False.elim (hp hx))
end Joining

end Katznelson.Lifting.Averaging
end
