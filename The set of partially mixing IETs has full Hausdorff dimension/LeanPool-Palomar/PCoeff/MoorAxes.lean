module

public import PCoeff.MoorScreen

/-! # The aggregate and word constraints persist on a smaller cell -/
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

variable {N : ℕ} {L : Tags k N}

namespace Screen
variable {B₀ : Screen k}


theorem aggregate (B₀ : Screen k) (p : Rows (Fin k)) (A : List (Fin k))
    (hR : 0 < R) (u : ℝ) (L : Tags k N) :
    restricts p B₀.i (B₀.cell p A R u L) (gather (outer B₀.i B₀.j)) (8*R) := by
  rintro x z ⟨v,_,hv⟩
  exact hv.total.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hR.le (by norm_num)) hv.area.le)

theorem beam (B₀ : Screen k) (p : Rows (Fin k)) (A : List (Fin k))
    (hR : 0 < R) (hu : 0 < u) (L : Tags k N) :
    Beam p B₀.i (B₀.cell p A R u L) A (8*R*u) := by
  apply beam_word
  · rintro x z ⟨v,_,hv⟩
    exact hv.pivot
  rintro x z ⟨v,_,hv⟩
  exact hv.word.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hR.le (by norm_num)) hu.le) hv.area.le)

end Screen

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
