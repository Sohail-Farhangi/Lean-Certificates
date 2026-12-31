module

public import PCoeff.Cloud
public import PCoeff.Regenerate
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Independent choices with a different alphabet at each site -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

namespace Independent
variable [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] (R : ∀ i, Law (σ i))


def law : Law (∀ i, σ i) where
  w x := ∏ i, (R i).w (x i)
  nn x := Finset.prod_nonneg fun i _ ↦ (R i).nn (x i)
  one := by
    rw [← Fintype.prod_sum (fun i x ↦ (R i).w x)]
    simp [Law.one]

def retain (s : Finset ι) (x y : ∀ i, σ i) (i : ι) := if i ∈ s then x i else y i

variable (s : Finset ι)

omit [Fintype ι] [∀ i, Fintype (σ i)] in
@[simp] theorem forget (x y : ∀ i, σ i) : retain s (retain s x y) = retain s x := by
  funext z i
  by_cases hi : i ∈ s <;> simp [retain,hi]

omit [Fintype ι] [∀ i, Fintype (σ i)] in
@[simp] theorem twice (x y : ∀ i, σ i) :
    retain s (retain s x y) (retain s y x) = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [retain,hi]

def exchange : Equiv.Perm ((∀ i, σ i) × (∀ i, σ i)) where
  toFun z := (retain s z.1 z.2, retain s z.2 z.1)
  invFun z := (retain s z.1 z.2, retain s z.2 z.1)
  left_inv := fun _ ↦ Prod.ext (twice _ _ _) (twice _ _ _)
  right_inv := fun _ ↦ Prod.ext (twice _ _ _) (twice _ _ _)

end Independent

end Radial

end PMix.Fixed
