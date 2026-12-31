module

public import PCoeff.FogProduct

/-! # A box of prescribed coordinate radii -/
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

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}


def chest (x : Fin k → ℝ) := Set.pi univ fun i ↦ Icc (-x i) (x i)

theorem chest_in : z ∈ chest x ↔ ∀ i, |z i| ≤ x i := by
  exact ⟨fun h i ↦ abs_le.mpr (h i (mem_univ _)),fun h i _ ↦ abs_le.mp (h i)⟩

theorem chest_vol (hx : ∀ i, 0 ≤ x i) :
    volume (chest x) = ENNReal.ofReal (∏ i, 2*x i) := by
  rw [chest,volume_pi,Measure.pi_pi,ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ mul_nonneg zero_le_two (hx i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.volume_Icc,sub_neg_eq_add,two_mul]

theorem chest_pair (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    volume (chest x ×ˢ chest z) = ENNReal.ofReal (∏ i, 4*(x i*z i)) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,chest_vol hx,chest_vol hz,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ mul_nonneg zero_le_two (hx i)),
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by ring

end Strand

end Hinge

end Prism
end PMix.Fixed
