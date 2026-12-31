module

public import PCoeff.MoorCost

/-! # Passing a triangular volume bound to every visit -/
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


def reached (p q : Rows (Fin k)) (E J : List (Arrow (Fin k))) (G : Set (Joint k)) :=
  ⋃ d : Port p E J q, d.event G

def Small (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (G : Set (Joint k)) (a : ℝ) :=
  normalizer p E J * pairedLaw p E J G ≤ ENNReal.ofReal a

theorem Fits.bound (H : Fits q w G Y S) (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (hx : ∀ m, 0 ≤ X m) (hy : ∀ m, 0 < Y m)
    (hw : ∀ x z, (x,z) ∈ G → ∀ m, |x m| ≤ X m*x w) :
    Small p E J (reached p q E J G) (expense X Y) := by
  obtain ⟨P,hP,_,he⟩ := H
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
    (visit_bound C hs hc hq w hP hx fun m ↦ (hy m).le)
  refine iUnion_mono fun d ↦ ?_
  rintro ⟨x,z⟩ ⟨h,h'⟩
  exact ⟨h,fun m ↦ ⟨hw _ _ h' m,he _ _ h' m⟩⟩

theorem Small.weaken (h : Small p E J G a) (hh : a ≤ b) : Small p E J G b :=
  le_trans h (ENNReal.ofReal_le_ofReal hh)

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
