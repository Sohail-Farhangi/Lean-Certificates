module

public import PCoeff.MistMissing
public import PCoeff.MistCorrect

/-! # Pricing the whole loser portion, including its failed starts -/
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


theorem weighted_bad (hz : z ∈ cone p) (G : Set ℝ) (i : Fin k) :
    Suspend.up p z i * share G (piece p.top x i) ≤ weight p x z G ∧
    dn p z i * share G (piece p.bottom x i) ≤ weight p x z G := by
  have h : Suspend.up p z i * share G (piece p.top x i) +
      dn p z i * share G (piece p.bottom x i) ≤ weight p x z G := by
    apply add_le_add
    · exact Finset.single_le_sum (f:=fun m ↦ Suspend.up p z m * share G (piece p.top x m))
        (fun m _ ↦ mul_nonneg (hz.1 m) measureReal_nonneg) (Finset.mem_univ i)
    exact Finset.single_le_sum (f:=fun m ↦ dn p z m * share G (piece p.bottom x m))
      (fun m _ ↦ mul_nonneg (hz.2 m) measureReal_nonneg) (Finset.mem_univ i)
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (hz.2 i)
      (show 0 ≤ share G (piece p.bottom x i) from measureReal_nonneg))).trans h
  exact (le_add_of_nonneg_left (mul_nonneg (hz.1 i)
    (show 0 ≤ share G (piece p.top x i) from measureReal_nonneg))).trans h

theorem bad_charge (he : Step p e r) (hp : p.Valid)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (G : Set ℝ) (Y : Fin k → ℝ) :
    |z e.winner| * share G (moved r e Y) ≤ weight r Y z G := by
  have h := signed he hp z
  have hz' := cone_step h hz
  have hh := weighted_bad (x:=Y) hz' G e.loser
  have hm := h.moved
  have hw := h.win_tail
  have hl := h.lose_tail
  unfold moved
  cases hs : e.side with
  | top =>
    refine le_trans ?_ hh.2
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have h₀ := hz.1 e.winner
    have h₁ := hz.2 e.loser
    have h₂ := hz.2 e.winner
    simp only [hs,Rows.winning,Rows.losing] at hw hl hm
    simp only [Suspend.up,dn] at h₀ h₁ h₂ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | bottom =>
    refine le_trans ?_ hh.1
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have h₀ := hz.2 e.winner
    have h₁ := hz.1 e.loser
    have h₂ := hz.1 e.winner
    simp only [hs,Rows.winning,Rows.losing] at hw hl hm
    simp only [Suspend.up,dn] at h₀ h₁ h₂ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
