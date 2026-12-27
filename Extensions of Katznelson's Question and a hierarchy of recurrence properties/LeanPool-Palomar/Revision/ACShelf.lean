module
public import Revision.ADWin
public import Revision.ACWord

/-! The precise two inputs to the comparison: interval convergence and a representation of the shift Gram matrix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock

def Uniform (P : Process → Prop) :=
  ∀ Z, P Z → ∀ w : Word Z, ∃ L, Ordinary w.x L

def Modelled (V : Times) (P : Process → Prop) :=
  ∀ Z, P Z → ∀ w : Word Z, (∀ l ∈ w, l.1.natDegree ≠ 0) →
    ∃ m : Model V, ∀ a c : ℤ, Tendsto
      (fun k => (block k).avg (fun n => ⟪w.x (n+a),w.x (n+c)⟫)) atTop
      (𝓝 ⟪m.orbit a,m.orbit c⟫)

variable {V : Times} {P : Process → Prop}

def test (hu : Uniform P) (hm : Modelled V P) (Z : Process) (hz : P Z)
    (w : Word Z) (h : ∀ l ∈ w, l.1.natDegree ≠ 0) : Trial V where
  E := Space Z
  norm := inferInstance
  inner := inferInstance
  x := w.x
  L := (hu Z hz w).choose
  ordinary := (hu Z hz w).choose_spec
  m := (hm Z hz w h).choose
  gram := (hm Z hz w h).choose_spec

def Shelf (hu : Uniform P) (hm : Modelled V P) (F : Set Poly) (t : Trial V) :=
  ∃ (Z : Process) (hz : P Z) (w : Word Z) (h : Word.Active F w),
    t = test hu hm Z hz w (fun l hl => (h l hl).2)

theorem start (hu : Uniform P) (hm : Modelled V P)
    (F : Set Poly) (_ : F.Finite) (hf : ∀ r ∈ F, r.natDegree = 0) :
    ∀ t, Shelf hu hm F t → ∀ n, t.x n = t.x 0 := by
  rintro _ ⟨Z,hz,w,h,rfl⟩
  exact Word.unvarying h hf

end Clock

end Katznelson.Lifting.Averaging
end
