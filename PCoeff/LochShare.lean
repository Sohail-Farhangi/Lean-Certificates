module

public import PCoeff.LochCell

/-! # Reading the same coordinate sums throughout one cell -/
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

variable {N : ℕ} {L : Tags k N}

variable {r₀ : Record k}


theorem share (hR : 0 < R) (hu : 0 < u)
    (hr : snapshot p i x z Q R u = r₀) (hg : Graded L (scaled r₀.1 u Q)) (j : Fin k) :
    Readout p i x z Q R u (cell p i j R u r₀ L) (64*R) := by
  constructor
  · intro F he
    have hh : F ∈ r₀.2.1 := by rw [← hr]; exact picture_mem.mpr he
    rintro y v ⟨Q',hv,hr',_⟩
    rw [← hr'] at hh
    have hs := picture_mem.mp hh
    rw [mul_one]
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hR]) hv.area.le)
  · intro F he
    have hh : F ∈ r₀.2.2.1 := by rw [← hr]; exact picture_mem.mpr he
    rintro y v ⟨Q',hv,hr',_⟩
    rw [← hr'] at hh
    have hs := picture_mem.mp hh
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hR]) hu.le) hv.area.le)
  intro m F he
  have hh : F ∈ r₀.2.2.2 m := by rw [← hr]; exact picture_mem.mpr he
  rintro y v ⟨Q',hv,hr',hg'⟩
  rw [← hr'] at hh
  have hs := picture_mem.mp hh
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ hv.area.le
  linarith only [mul_le_mul_of_nonneg_left (balance hg' hg hu m) hR.le]

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
