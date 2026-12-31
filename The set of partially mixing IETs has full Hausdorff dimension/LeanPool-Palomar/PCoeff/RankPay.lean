module

public import PCoeff.RankStack
public import PCoeff.RankSum

/-! # Wandering sections cost at most the total drop -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}


theorem Wandering.bound (h : Wandering σ δ G) (hd : ∀ i, 0 ≤ δ i)
    (hg : ∀ i, MeasurableSet (G i)) (hb : ∀ i, G i ⊆ Icc L B)
    (hl : L ≤ B) :
    ∑ i, volume.real (G i) ≤ ∑ i, δ i := by
  refine eliminates (K:=(n:ℝ)*B-(n:ℝ)*L) ?_
  intro m
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ h.stack hd hg hb hl i m
  rw [stack_sum σ (fun i ↦ volume.real (G i)),Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hh
  unfold cost at hh
  rw [stack_sum] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

end RankBand

end PMix.Fixed
