module
public import Covers.Circuit

/-! Eleven normals and a library of positively spanning tetrahedra, checked by the kernel. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

abbrev Index := Fin 11
abbrev Quad := Index × Index × Index × Index
abbrev Code := Fin 31

def row : Index → Row :=
  ![(-21,13,-8),
    (13,-20,11),
    (-2,-21,15),
    (18,19,-1),
    (11,21,-11),
    (-18,-18,5),
    (-14,-20,-9),
    (-25,-3,-8),
    (24,4,8),
    (5,23,-11),
    (-23,-8,-8)]

def boxes : Code → Quad :=
  ![(8,6,1,0),
    (9,8,7,1),
    (9,8,7,6),
    (8,9,6,2),
    (9,10,8,2),
    (7,5,4,2),
    (9,5,4,2),
    (5,4,3,2),
    (4,5,2,0),
    (2,4,1,0),
    (3,4,1,0),
    (3,6,1,0),
    (7,8,6,0),
    (5,4,3,1),
    (8,9,6,5),
    (3,7,1,0),
    (10,3,2,1),
    (8,6,5,0),
    (10,4,3,2),
    (3,10,1,0),
    (7,8,5,4),
    (5,8,4,0),
    (8,10,1,0),
    (9,7,1,0),
    (9,10,1,0),
    (5,6,4,3),
    (10,9,2,1),
    (6,5,3,0),
    (9,10,4,2),
    (7,9,2,1),
    (9,10,8,7)]

def Good (q : Quad) := oriented (row q.1) (row q.2.1) (row q.2.2.1) (row q.2.2.2)
instance goodDec (q : Quad) : Decidable (Good q) := oriDec _ _ _ _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem boxes_correct : ∀ k : Code, Good (boxes k) := by decide +kernel

def hold (A : Index → Prop) (q : Quad) := A q.1 ∧ A q.2.1 ∧ A q.2.2.1 ∧ A q.2.2.2
instance holdDec (A : Index → Prop) [DecidablePred A] (q : Quad) : Decidable (hold A q) := by
  unfold hold; infer_instance

theorem hits {y : Vec} (hy : UnitVec y) {A : Index → Prop} (k : Code)
    (h : hold A (boxes k)) : ∃ i, A i ∧ 0 < atV (row i) y := by
  rcases meet (boxes_correct k) hy with e|e|e|e
  · exact ⟨_,h.1,e⟩
  · exact ⟨_,h.2.1,e⟩
  · exact ⟨_,h.2.2.1,e⟩
  exact ⟨_,h.2.2.2,e⟩

end Katznelson.Eleven.Charts
end
