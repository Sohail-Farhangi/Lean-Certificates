module

public import PCoeff.HingePlate
public import PCoeff.HingePinch

/-! # An open family of admissible heights before shrinking -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


def seed (p : Rows (Fin k)) (i j w : Fin k) (d : ℝ) :=
  {z : Fin k → ℝ | d < z i ∧ z w < 0 ∧ 0 < z i + z w ∧
    0 < ∑ m, z m ∧ |z j| < 1 ∧
    total p z < 1/2 ∧ total p (select i w z) < 1/2}

def nursery (p : Rows (Fin k)) (i j w : Fin k) (d : ℝ) :=
  interior (cone p) ∩ seed p i j w d

theorem continuous_select (i w : Fin k) : Continuous (select i w) := by
  apply continuous_pi
  intro m
  change Continuous (fun z : Fin k → ℝ ↦ if m ∈ ({i,w} : Finset (Fin k)) then z m else 0)
  split <;> [exact continuous_apply m; exact continuous_const]

theorem seed_open (p : Rows (Fin k)) (i j w : Fin k) (d : ℝ) : IsOpen (seed p i j w d) := by
  have hh := (total p).continuous_of_finiteDimensional
  unfold seed
  simp only [Set.ofPred_and]
  refine (isOpen_lt continuous_const (continuous_apply i)).inter ?_
  refine (isOpen_lt (continuous_apply w) continuous_const).inter ?_
  refine (isOpen_lt continuous_const ((continuous_apply i).add (continuous_apply w))).inter ?_
  refine (isOpen_lt continuous_const (continuous_finsetSum _ (fun m _ ↦ continuous_apply m))).inter ?_
  refine (isOpen_lt (continuous_apply j).abs continuous_const).inter ?_
  exact (isOpen_lt hh continuous_const).inter
    (isOpen_lt (hh.comp (continuous_select i w)) continuous_const)

theorem nursery_open (p : Rows (Fin k)) (i j w : Fin k) (d : ℝ) :
    IsOpen (nursery p i j w d) := isOpen_interior.inter (seed_open ..)

theorem sum_select (h : i ≠ w) (z : Fin k → ℝ) :
    (∑ m, select i w z m) = z i + z w := by
  unfold select
  rw [← Finset.sum_filter,show Finset.univ.filter (fun m ↦ m ∈ ({i,w} : Finset (Fin k))) =
    {i,w} by ext; simp,Finset.sum_pair h]

end Hinge

end Prism
end PMix.Fixed
