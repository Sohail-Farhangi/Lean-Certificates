module

public import PCoeff.LochNear

/-! # The highest occupied relative level forces a saving -/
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


theorem refute (h : Range Q (2^N) u) (hn : (1:ℝ) < 2^N) (hu : 0 < u)
    (hu' : u ≤ 1) (hq : ∀ m, 0 < Q m)
    (hg : Graded L (scaled (near u Q) u Q)) : False := by
  have hne : N ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨m,hm⟩ := hg.high.resolve_left hne
  have hk : N ≤ k*N := Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt m.isLt)
  obtain ⟨hx,hy⟩ := h.relative hn.le hu hu' hq m
  rw [← pow_mul,mul_comm N k] at hy
  rcases lt_max_iff.mp hm with he|he
  · have hl := (hg.small m).low ((Nat.zero_le _).trans_lt he)
    rw [abs_of_pos (inv_pos.mpr (hg.pos m))] at hl
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) he).not_ge (hl.trans hy)
  have hl := (hg.large m).low ((Nat.zero_le _).trans_lt he)
  rw [abs_of_pos (hg.pos m)] at hl
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (hk.trans_lt he)).not_ge (hl.trans hx)

theorem balance (hg : Graded L (scaled S u Q)) (hg' : Graded L (scaled S u v))
    (hu : 0 < u) (m : Fin k) : Q m ≤ 64 * v m := by
  have hh : scaled S u Q m ≤ 64 * scaled S u v m := by
    linarith only [hg.upper m,hg'.lower m]
  rw [scaled,scaled,← mul_div_assoc] at hh
  exact (div_le_div_iff_of_pos_right (base_pos hu _ _)).mp hh

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
