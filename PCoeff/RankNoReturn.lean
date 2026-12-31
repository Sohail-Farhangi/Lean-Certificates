module

public import PCoeff.RankRoute

/-! # Return-free fibres for a head event -/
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

variable {D : Board p x f n d} {A : Set ℝ}


theorem Board.wandering (D : Board p x f n d) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hd : 0 < d) (ha : A ⊆ Head p x f n d)
    (hi : ∀ a ∈ A, Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a)) :
    Wandering D.perm D.drop (D.fibre A) := by
  intro j t ht m hg
  change t+D.basePt j ∈ D.sectionAt A j at ht
  change t-cost D.perm D.drop j (m+1)+D.basePt (D.perm^[m+1] j) ∈
    D.sectionAt A (D.perm^[m+1] j) at hg
  exact wander (D.trace j t) hp hx hd (ha ht.1) (ha hg.1).1 (next_inj (hi _ ht.1))
    (by simp [cost]) ht.2.symm (m:=m) rfl hg.2.symm

end RankBand

end PMix.Fixed
