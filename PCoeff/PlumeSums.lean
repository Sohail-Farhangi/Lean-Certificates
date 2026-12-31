module

public import PCoeff.PlumeProfile

/-! # Normalizing the aggregate constraints -/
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

theorem Profile.sums (ha : 0 < a) (ht : 0 < t)
    (hr : a < P.expand a t x P.main) :
    |z P.pivot| ≤ 4 ∧ |gather P.rest z| ≤ 8 := by
  have hh (s : ℝ) (he : P.expand a t x P.main * |t*s| ≤ a*t) : |s| ≤ 1 := by
    have hm := (mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)).trans he
    rw [abs_mul,abs_of_pos ht,mul_le_mul_iff_right₀ ha] at hm
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hm) ht
  have hs := h.signed
  have hu := h.aux
  rw [P.lift_sum,abs_neg] at hs
  rw [P.lift_aux] at hu
  exact ⟨(hh _ hs).trans (by norm_num),(hh _ hu).trans (by norm_num)⟩

theorem Profile.ordered (ha : 0 < a) (ht : 0 < t) (hm : m ∈ P.rare) :
    |x P.pivot| ≤ |x m| ∧ |x m| ≤ 4 := by
  have he (l) (hl : l ∈ P.rare) : P.expand a t x l = a*t*x l := by
    rw [P.expand_at,horizontal,ite_eq_right (show l ≠ P.win by rintro rfl;exact P.clear hl),
      ite_eq_left hl]
  have hh := h.rare m hm
  have hp := h.pos P.pivot
  have hk := h.pos m
  rw [he m hm,he _ P.mem] at hh
  rw [he _ P.mem] at hp
  rw [he m hm] at hk
  have hu := mul_pos ha ht
  rw [abs_of_pos (pos_of_mul_pos_right hp hu.le),abs_of_pos (pos_of_mul_pos_right hk hu.le)]
  exact ⟨le_of_mul_le_mul_left hh.1 hu,le_of_mul_le_mul_left (by linarith only [hh.2]) hu⟩

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
