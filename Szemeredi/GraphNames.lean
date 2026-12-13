module
public import Szemeredi.GraphAsymptotic
public import Szemeredi.GraphApprox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # A common finite alphabet recording the requisite events -/

open Presentation
namespace Diagram
variable {X Y R J G : Type} [MeasurableSpace X] [MeasurableSpace Y]
   [Semigroup G] [Fintype J] (D : Diagram J Y R X) (V : Motions G R X)

abbrev RowIndex (R X : Type) [MeasurableSpace X] := R × Events X
abbrev LawIndex (J Y : Type) [MeasurableSpace Y] := Bool × {A // A ∈ boxes J Y}

def condition (i : RowIndex R X) := D.row i.1 ⁻¹' i.2.val

def collect {B : Type} (n : J → Y → B) (z : Cell J Y) (j : J) := n j (z j)

omit [Fintype J] in
theorem measurable_collect {B : Type} [MeasurableSpace B] {n : J → Y → B}
    (hn : ∀ j, Measurable (n j)) : Measurable (collect n) :=
  measurable_pi_iff.mpr fun j => (hn j).comp (measurable_pi_apply _)

variable {D}
structure Recording (D : Diagram J Y R X) (F : Finset (RowIndex R X))
    (K : Finset (LawIndex J Y)) (B : Type) [MeasurableSpace B] where
  code : J → Y → B
  meas : ∀ j, Measurable (code j)
  observe : F → Set B
  recorded : ∀ i, code (D.face i.val.1) ⁻¹' observe i = D.condition i.val
  decode : K → Set (Cell J B)
  decoded : ∀ k, collect code ⁻¹' decode k = k.val.2.val

open scoped Classical
def paint {Z : Type} (A : Set Z) (z : Z) : Bool := decide (z ∈ A)

theorem paint_meas {Z : Type} [MeasurableSpace Z] {A : Set Z} (ha : MeasurableSet A) :
    Measurable (paint A) := by
  have h : paint A = A.piecewise (fun _ => true) (fun _ => false) := by
    ext z
    by_cases hz : z ∈ A <;> simp [paint,Set.piecewise,hz]
  rw [h]
  exact Measurable.piecewise ha measurable_const measurable_const

def recording (D : Diagram J Y R X) (F : Finset (RowIndex R X)) (K : Finset (LawIndex J Y)) :
    Recording D F K (F ⊕ K → Bool) := by
  have h (k : K) : ∃ A : J → Set Y, (∀ j, MeasurableSet (A j)) ∧ box A = k.val.2.val :=
    k.val.2.property
  choose A ha he using h
  let c (j : J) (y : Y) (k : F ⊕ K) :=
    Sum.elim (fun i : F => paint (D.condition i.val) y) (fun l : K => paint (A l j) y) k
  refine ⟨c,?_,fun i => {z | z (.inl i) = true},?_,
    fun k => {z | ∀ j, z j (.inr k) = true},?_⟩
  · intro j
    apply measurable_pi_iff.mpr
    rintro (i|k)
    · exact paint_meas (i.val.2.property.preimage (D.meas _))
    · exact paint_meas (ha k j)
  · intro i
    ext y
    simp [c,paint]
  · intro k
    rw [← he k]
    ext z
    simp [collect,c,paint,box]

end Diagram
end Szemeredi.Graph
