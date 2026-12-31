module

public import PCoeff.RankClear
public import PCoeff.EdgePull

/-! # A narrower piece cannot support the wide column -/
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

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {e : Arrow (Fin k)}


theorem integral (l : List (Arrow (Fin k))) (i j : Fin k) :
    ∃ n : ℕ, (n:ℝ) = product ℝ l i j := by
  have h := natural_vector (itinerary l j) i
  rwa [transported,vector_one,mulVec_single_one] at h

theorem evades (h : Walk r l q) (hw : Widths l Y X)
    (hy : Y i < X w) :
    (product ℝ l *ᵥ Pi.single w 1) i = 0 := by
  rw [mulVec_single_one]
  change product ℝ l i w = 0
  have hX := (h.width_iff.mp hw).1
  obtain ⟨n,hn⟩ := integral l i w
  have he : product ℝ l i w * X w ≤ Y i := by
    rw [(h.width_iff.mp hw).2]
    exact Finset.single_le_sum (f:=fun j ↦ product ℝ l i j * X j)
      (fun j _ ↦ mul_nonneg (by obtain ⟨m,hm⟩ := integral l i j; rw [← hm]; positivity)
        (hX j).le) (mem_univ w)
  by_cases h0 : n = 0
  · rw [← hn,h0,Nat.cast_zero]
  have hh : (1:ℝ) ≤ product ℝ l i w := by rw [← hn]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  exact False.elim (hy.not_ge ((le_mul_of_one_le_left (hX w).le hh).trans he))

theorem narrow_tie (he : Step p e r) (h : Walk r l q) (hw : Widths l Y X)
    (hy : Y e.winner < X w) :
    (product ℝ (e::l) *ᵥ Pi.single w 1) e.winner =
      (product ℝ (e::l) *ᵥ Pi.single w 1) e.loser := by
  rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,
    e.mul_winner,e.mul_other _ he.1.symm,evades h hw hy,zero_add]

end Rank

end Hinge

end Prism
end PMix.Fixed
