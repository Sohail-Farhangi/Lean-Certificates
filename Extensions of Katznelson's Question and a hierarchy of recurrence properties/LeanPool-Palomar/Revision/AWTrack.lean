module
public import Revision.AWEnergy
public import Revision.AWShiftLaw
public import Revision.AWSplice

/-! Polynomial products and the Cauchy criterion for averages over arbitrary pairs of long intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

abbrev Track (Z : Process) := List (Col × Field Z)
def applyCol (q : Col) (t : ℤ) (f : Field Z) : Field Z := fun x => (f x).roll ((q x).eval t)
def evaluate : Track Z → ℤ → Field Z
  | [], _ => 1
  | (q,f)::l, t => applyCol q t f * evaluate l t

theorem start_pair (l : Track Z) (q : Col) (f : Field Z) (t : ℤ) :
    evaluate ((q,f)::l) t = applyCol q t f * evaluate l t := rfl

theorem start_nil (t : ℤ) : evaluate ([] : Track Z) t = 1 := rfl

def Fit (F : Set Col) (l : Track Z) := ∀ u ∈ l, u.1 ∈ F

def diff (f : ℤ → Field Z) (α β : Weight) :=
  split (blend α f) (blend β f)

def CauchyTest (M : Mean Key) (f : ℤ → Field Z) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b c : ℤ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    let y := diff f (shift b (block m)) (shift c (block n))
    gram M y y < ε

theorem CauchyTest.along {f : ℤ → Field Z} (h : CauchyTest M f)
    (B C : Run) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in Walsh.along, gram M (diff f (B.atI j) (C.atI j)) (diff f (B.atI j) (C.atI j)) < ε := by
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [(eventually_ge_atTop N).filter_mono down] with j hj
  exact hN _ _ _ _ (hj.trans (B.large j)) (hj.trans (C.large j))
end Walsh

end Katznelson.Lifting.Averaging
end
