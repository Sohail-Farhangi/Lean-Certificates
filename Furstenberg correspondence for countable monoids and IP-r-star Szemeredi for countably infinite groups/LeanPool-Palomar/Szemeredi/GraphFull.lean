module
public import Szemeredi.GraphExterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The full semigroup of face maps and times -/

variable {Y G J X R : Type*} [MeasurableSpace Y] [MeasurableSpace X]

structure Endo (μ : ProbabilityMeasure Y) where
  toFun : Y → Y
  mp : MeasurePreserving toFun (μ : Measure Y) (μ : Measure Y)

namespace Endo
variable {μ : ProbabilityMeasure Y}

instance : CoeFun (Endo μ) (fun _ => Y → Y) := ⟨Endo.toFun⟩

@[ext] theorem ext {a b : Endo μ} (h : ∀ y, a y = b y) : a = b := by
  cases a
  cases b
  congr
  exact funext h

instance : Monoid (Endo μ) where
  one := ⟨id,MeasurePreserving.id _⟩
  mul a b := ⟨a ∘ b,a.mp.comp b.mp⟩
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  one_mul _ := rfl

@[simp] theorem one_apply (y : Y) : (1 : Endo μ) y = y := rfl
@[simp] theorem mul_apply (a b : Endo μ) (y : Y) : (a*b) y = a (b y) := rfl

def conjugate (a b : Endo μ) (h : b*a = 1) : Endo μ →ₙ* Endo μ where
  toFun s := a*s*b
  map_mul' s t := by
    simp only [mul_assoc]
    rw [← mul_assoc b a,h,one_mul]

end Endo

structure Diagram (J Y R X : Type*) [MeasurableSpace Y] [MeasurableSpace X] where
  marg : J → ProbabilityMeasure Y
  ref : ProbabilityMeasure (Cell J Y)
  wit : ProbabilityMeasure (Cell J Y)
  href : ∀ j, MeasurePreserving (fun z => z j) (ref : Measure (Cell J Y)) (marg j : Measure Y)
  hwit : ∀ j, MeasurePreserving (fun z => z j) (wit : Measure (Cell J Y)) (marg j : Measure Y)
  face : R → J
  row : R → Y → X
  meas : ∀ r, Measurable (row r)

structure Motions (G R X : Type*) [Semigroup G] [MeasurableSpace X] where
  move : R → G → X → X
  comp : ∀ i g h x, move i (g*h) x = move i g (move i h x)
  measurable : ∀ i g, Measurable (move i g)

namespace Diagram
variable (D : Diagram J Y R X) [Semigroup G] (V : Motions G R X)

abbrev Maps := ∀ j, Endo (D.marg j)
abbrev Times (G : Type*) := G × D.Maps

def faces (G : Type*) [Semigroup G] : FaceAction (D.Times G) J Y where
  act s j := s.2 j
  comp _ _ _ _ := rfl
  marg := D.marg
  mp s j := (s.2 j).mp

def present : Presentation (D.Times G) G X J Y R where
  maps := D.faces G
  time := ⟨Prod.fst,fun _ _ => rfl⟩
  face := D.face
  row := D.row
  meas := D.meas
  move := V.move
  comp := V.comp
  measurable := V.measurable
  ref := D.ref
  wit := D.wit
  href := D.href
  hwit := D.hwit

def applyMaps (a : D.Maps) (z : Cell J Y) (j : J) := a j (z j)

structure Symmetry (u : X → X) where
  a : D.Maps
  ref : MeasurePreserving (D.applyMaps a) (D.ref : Measure (Cell J Y)) (D.ref : Measure (Cell J Y))
  wit : MeasurePreserving (D.applyMaps a) (D.wit : Measure (Cell J Y)) (D.wit : Measure (Cell J Y))
  equiv : ∀ i, ∀ᵐ y ∂(D.marg (D.face i) : Measure Y),
    D.row i (a (D.face i) y) = u (D.row i y)

def Symmetry.exterior {u : X → X} (a : D.Symmetry u) (b : D.Maps) (h : b*a.a = 1)
    (hu : Measurable u) (hc : ∀ i g x, V.move i g (u x) = u (V.move i g x)) :
    (D.present V).Exterior where
  perm := {
    toFun s := (s.1,fun j => Endo.conjugate (a.a j) (b j) (congrFun h j) (s.2 j))
    map_mul' := fun s t => Prod.ext rfl (funext fun j =>
      map_mul (Endo.conjugate (a.a j) (b j) (congrFun h j)) (s.2 j) (t.2 j)) }
  time _ := rfl
  faceMap j := a.a j
  preserve j := (a.a j).mp
  reference := a.ref
  witness := a.wit
  intertwine s j y := by
    have hy : b j (a.a j y) = y :=
      congrArg (fun z : D.Maps => z j y) h
    change a.a j (s.2 j y) = a.a j (s.2 j (b j (a.a j y)))
    rw [hy]
  physical := u
  meas := hu
  equiv := a.equiv
  commute := hc

end Diagram
end Szemeredi.Graph
