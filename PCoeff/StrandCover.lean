module

public import PCoeff.StrandCost

/-! # Summing the terminal volumes over the finite Rauzy class -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

open Return
variable {E J : List (Arrow (Fin k))} {H : Block p E J 1}


open Dock PMix.Marker Radial
variable {δ : ℝ}

abbrev Charts (p : Rows (Fin k)) := {q : Rows (Fin k) // Reach p q}

instance (p : Rows (Fin k)) : Finite (Charts p) := (reach_finite p).to_subtype

def cover (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u δ : ℝ) :=
  ⋃ q : Charts p, ⋃ w : Fin k, visits p q.val E J w u δ

def upperCost (p : Rows (Fin k)) (u δ : ℝ) :=
  ∑' q : Charts p, ∑' w : Fin k, costCell q.val w u δ

theorem cover_bound (D : Cut p E J) (hs : Standard p) (hc : Clean (E++J)) :
    normalizer p E J * pairedLaw p E J (cover p E J u δ) ≤ upperCost p u δ := by
  unfold cover upperCost
  apply (mul_le_mul_of_nonneg_left (measure_iUnion_le _) (bot_le)).trans
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  apply (mul_le_mul_of_nonneg_left (measure_iUnion_le _) (bot_le)).trans
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun _ ↦ visit_bound D hs hc q.property

end Strand

end Hinge

end Prism
end PMix.Fixed
