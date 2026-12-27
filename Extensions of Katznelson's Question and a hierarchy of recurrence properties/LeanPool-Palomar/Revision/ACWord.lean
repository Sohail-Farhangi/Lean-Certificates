module
public import Revision.ACSignal

/-! Products of translates. Only the active polynomials participate in the induction. -/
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

abbrev Word (Z : Process) := List (Poly × Signal Z)
namespace Word
variable {Z : Process}

def raw : Word Z → ℤ → Signal Z
  | [], _ => Signal.const Z 1
  | (p,f) :: w, n => (f.turn (p.eval n)).pair (raw w n)

def x (w : Word Z) (n : ℤ) : Space Z := (raw w n).vec

theorem raw_cons (l : Poly × Signal Z) (w : Word Z) (n : ℤ) (y : Z.Y) :
    raw (l :: w) n y = l.2 (Z.R (l.1.eval n) y) * raw w n y := by
  cases l
  rfl

theorem raw_append (w w' : Word Z) (n : ℤ) (y : Z.Y) :
    raw (w ++ w') n y = raw w n y * raw w' n y := by
  induction w with
  | nil => simp [raw,Signal.const]
  | cons l w ih => rw [List.cons_append,raw_cons,raw_cons,ih,mul_assoc]

def Active (F : Set Poly) (w : Word Z) :=
  ∀ l ∈ w, l.1 ∈ F ∧ l.1.natDegree ≠ 0

def Uses (F : Set Poly) (w : Word Z) := ∀ l ∈ w, l.1 ∈ F

def clean (w : Word Z) : Word Z := w.filter (fun l => l.1.natDegree != 0)

theorem Uses.clean {F : Set Poly} {w : Word Z} (h : Uses F w) :
    Active F (clean w) := by
  intro l hl
  obtain ⟨hm,hn⟩ := List.mem_filter.mp hl
  exact ⟨h _ hm,bne_iff_ne.mp hn⟩

theorem unvarying {F : Set Poly} {w : Word Z} (h : Active F w)
    (hz : ∀ r ∈ F, r.natDegree = 0) (n : ℤ) : x w n = x w 0 := by
  cases w with
  | nil => rfl
  | cons l w =>
    obtain ⟨hl,hn⟩ := h l List.mem_cons_self
    exact (hn (hz _ hl)).elim

end Word
end Clock

end Katznelson.Lifting.Averaging
end
