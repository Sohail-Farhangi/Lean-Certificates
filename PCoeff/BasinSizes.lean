module

public import PCoeff.BasinWord

/-! # Counting the thin coordinates on opposite axes -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}


def size (S : Finset (Fin k)) (R u : ℝ) : Space k :=
  fun m ↦ R * if m ∈ S then u else 1

theorem size_nn (S : Finset (Fin k)) (hR : 0 ≤ R) (hu : 0 ≤ u) (m : Fin k) :
    0 ≤ size S R u m := mul_nonneg hR (ite_nonneg hu zero_le_one)

theorem sizes (S Z : Finset (Fin k)) (R u : ℝ) :
    (∏ m, 4*(2*size S R u m*size Z R u m)) = (8*R^2)^k*u^(S.card+Z.card) := by
  have hh (m : Fin k) : 4*(2*size S R u m*size Z R u m) =
      8*R^2*(if m ∈ S then u else 1)*(if m ∈ Z then u else 1) := by
    unfold size
    ring
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Finset.prod_filter,
    ← Finset.prod_filter,Finset.prod_const,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  simp [pow_add,mul_assoc]

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
