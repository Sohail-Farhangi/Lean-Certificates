module

public import PCoeff.PlumeProfile

/-! # Expansion outside the rare labels -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}
namespace Plan
variable {F : ℝ → Set (Joint k)} {K : ℝ} {W : Set (Joint k)}

variable (h : P.Profile p (a*t) (P.expand a t x) (P.lift t z))
include h

theorem Profile.rest_bound (ha : 0 < a) (ht : 0 < t) (hm : m ∈ P.rest) :
    |x m| * |z m| ≤ 1 ∧ |x m| * height p (P.lift t z) m ≤ t := by
  obtain ⟨hl,hv⟩ := Finset.mem_sdiff.mp hm
  have hn := ((P.outer_at _).mp hl).2
  have hh := h.each _ hl
  have hp := h.pos m
  rw [P.expand_at,horizontal,ite_eq_right hn,ite_eq_right hv] at hh hp
  rw [P.lift_rest _ _ hm,abs_mul,abs_of_pos ht] at hh
  rw [abs_of_pos (pos_of_mul_pos_right hp ha.le)]
  exact ⟨le_of_mul_le_mul_left (by linarith only [hh.2]) (mul_pos ha ht),
    le_of_mul_le_mul_left (by linarith only [hh.1]) ha⟩

theorem Profile.scaled_each (ha : 0 < a) (ht : 0 < t)
    (hm : m ∈ P.outer) (hn : m ≠ P.pivot) : |x m| * |z m| ≤ 1 := by
  by_cases hr : m ∈ P.rare
  · have hi := ((P.outer_at _).mp hm).2
    have hh := (h.each m hm).2
    have hp := h.pos m
    rw [P.expand_at,horizontal,ite_eq_right hi,ite_eq_left hr] at hp hh
    rw [P.lift_rare _ _ hr hn] at hh
    rw [abs_of_pos (pos_of_mul_pos_right hp (mul_pos ha ht).le)]
    exact le_of_mul_le_mul_left (by linarith only [hh]) (mul_pos ha ht)
  exact (h.rest_bound ha ht (Finset.mem_sdiff.mpr ⟨hm,hr⟩)).1

theorem Profile.scaled_flags (ha : 0 < a) (ht : 0 < t) (hm : m ∈ P.rest) :
    |x m| * |position p.top (P.lift t z) m| ≤ t ∧
      |x m| * |position p.bottom (P.lift t z) m| ≤ t := by
  have hh := (h.rest_bound ha ht hm).2
  have he := Cavity.prefix_le h.room m
  exact ⟨(mul_le_mul_of_nonneg_left he.1 (abs_nonneg _)).trans hh,
    (mul_le_mul_of_nonneg_left he.2 (abs_nonneg _)).trans hh⟩

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
