module

public import PCoeff.LochNested

/-! # Calibrated sums that can be passed to a common comparison set -/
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

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}


structure Readout (p : Rows (Fin k)) (w : Fin k) (x z Q : Space k) (R u : ℝ)
    (G : Set (Joint k)) (K : ℝ) : Prop where
  unit : ∀ F, |gather F z| * x w ≤ R * (height p z ⬝ᵥ x) → Looks p w G K F 1
  short : ∀ F, |gather F z| * x w ≤ R*u * (height p z ⬝ᵥ x) → Looks p w G K F u
  localize : ∀ m F, |gather F z| * x w ≤ R*Q m * (height p z ⬝ᵥ x) → Looks p w G K F (Q m)

def Qualified (p : Rows (Fin k)) (w : Fin k) (x z Q : Space k) (R u : ℝ) :=
  ∀ {G K X b a}, Readout p w x z Q R u G K →
    Price p w G X Q K b a u → 1 < a ∧ Range Q a u

theorem Price.strict (h : Price p w G X Q R b K u)
    (ha : Anchor p w G X Q R b u H₀) : 1 < K :=
  (lt_mul_iff_one_lt_left h.small).mp (h.high ha.core.finish)

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
