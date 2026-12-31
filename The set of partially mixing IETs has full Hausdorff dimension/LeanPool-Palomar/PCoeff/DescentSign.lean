module

public import PCoeff.DescentNext

/-! # The active endpoint and its nonzero increment -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


theorem winner_ne (he : Step p e q) (hq : q.Valid) (hc : z ∈ cone q)
    (hs : e.side = side z) (hz : ∑ i, z i ≠ 0) : z e.winner ≠ 0 := by
  have h := winner_end he
  rw [hs,side] at h
  split at h
  next hh =>
    change Terminal q.bottom e.winner at h
    have ht := h.total hq.2.1 (fun j ↦ (hq.2.2 j).2) z
    have hu : position q.bottom z e.winner ≤ 0 := neg_nonneg.mp (hc.2 _)
    exact ne_of_gt (by linarith)
  next hh =>
    change Terminal q.top e.winner at h
    have ht := h.total hq.1 (fun j ↦ (hq.2.2 j).1) z
    have hu : 0 ≤ position q.top z e.winner := hc.1 _
    exact ne_of_lt (by linarith [lt_of_le_of_ne (le_of_not_gt hh) hz])

theorem Armed.winner (ha : Armed S q z) (he : Step p e q)
    (hs : e.side = side z) (hz : ∑ i, z i ≠ 0) : e.winner ∈ S := by
  obtain ⟨A,h⟩ := winner_end he
  rw [hs,side] at h
  split at h
  next hh =>
    obtain ⟨i,hi,B,hb⟩ := ha.1 hh
    change q.bottom = A++[e.winner] at h
    rwa [last_eq (h.symm.trans hb)]
  next hh =>
    obtain ⟨i,hi,B,hb⟩ := ha.2 (lt_of_le_of_ne (le_of_not_gt hh) hz)
    change q.top = A++[e.winner] at h
    rwa [last_eq (h.symm.trans hb)]

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
