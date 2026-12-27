module
public import Revision.AYCount

/-! The cylinder specifying a polynomial pattern on a path. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive
variable {Z : Process} {A : Set Z.Y} {F : List Poly}
def box (Z : Process) (A : Set Z.Y) (F : List Poly) : Set (Joining.Path Z) :=
  {z | ∀ p ∈ F, z p ∈ A}

theorem read_box (h : Z.Pos A) (F : List Poly) (z : Joining.Path Z) :
    read (product h F) z = (box Z A F).indicator (fun _ => (1:ℂ)) z := by
  induction F with
  | nil => simp [product,Joining.read,box]
  | cons p F ih =>
    change A.indicator (fun _ => (1:ℂ)) (z p) * read (product h F) z = _
    rw [ih]
    have he : z ∈ box Z A (p::F) ↔ z p ∈ A ∧ z ∈ box Z A F := by simp [box]
    by_cases a : z p ∈ A <;> by_cases b : z ∈ box Z A F <;> simp [Set.indicator,he,a,b]

theorem box_meas (h : MeasurableSet A) (F : List Poly) : MeasurableSet (box Z A F) := by
  induction F with
  | nil => simp [box]
  | cons p F ih =>
    rw [show box Z A (p::F) = (fun z => z p) ⁻¹' A ∩ box Z A F by ext; simp [box]]
    exact ((measurable_pi_apply p) h).inter ih

end Katznelson.Lifting.Averaging.Positive
end
