module

public import PCoeff.MoorScreen

/-! # Vertical and horizontal bounds on a single height cell -/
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


theorem inflate (hR : 0 < R) (hA : 0 < a) (hg : Graded L v)
    (h : b ≤ R * v m * a) : b ≤ 8*R*gauge L m*a := by
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left (hg.upper m) hR.le]) hA.le)

theorem Profile.across (hv : B₀.Profile p A R u v x z)
    (hg : Graded L v) (m) :
    |x m| ≤ widths B₀.i B₀.j (8*R) u (gauge L) m * x B₀.i := by
  rw [widths,div_mul_eq_mul_div,le_div_iff₀ (gauge_pos L m)]
  have hh := mul_le_mul_of_nonneg_left (hg.lower m) (abs_nonneg (x m))
  have he := hv.horizontal m
  unfold size at he ⊢
  linarith only [hh,he]

theorem initial (B₀ : Screen k) (p : Rows (Fin k)) (A : List (Fin k))
    (hR : 0 < R) (u : ℝ) (L : Tags k N) :
    Billed p B₀.i (B₀.cell p A R u L) (widths B₀.i B₀.j (8*R) u (gauge L))
      (depth (8*R) (gauge L)) ∅ (start k (8*R) u) := by
  refine ⟨_,fun m ↦ mul_pos (by positivity : 0 < 8*R) (gauge_pos L m),fun _ _ ↦ rfl,
    fits_id ?_,(start_cost B₀.ne (gauge_pos L) (8*R) u).le⟩
  rintro x z ⟨v,hg,hv⟩ m
  exact inflate hR hv.area hg (hv.vertical m)

end Screen

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
