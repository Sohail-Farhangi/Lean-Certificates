module

public import PCoeff.MoorGrade

/-! # Scale bounds with a uniform factor of eight -/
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


namespace Graded
variable (h : Graded L v)
include h

theorem one (hi : v i = 1) : gauge L i = 1 := by
  simp [gauge,(h.small i).zero (by norm_num [hi]),(h.large i).zero (by norm_num [hi])]

theorem pair (m) : |(v m)⁻¹| * |v m| ≤ 1 := by
  rw [← abs_mul,inv_mul_cancel₀ (h.pos m).ne',abs_one]

theorem upper (m) : v m ≤ 8 * gauge L m := by
  simpa only [gauge,abs_of_pos (h.pos m),mul_div_assoc] using
    (h.small m).cap (h.large m) (h.pair m)

theorem lower (m) : gauge L m ≤ 8 * v m := by
  have hh := (h.large m).cap (h.small m) (by rw [mul_comm]; exact h.pair m)
  rw [abs_of_pos (inv_pos.mpr (h.pos m))] at hh
  unfold gauge
  have ht := h.pos m
  field_simp at hh ⊢
  linarith only [hh]

end Graded

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
