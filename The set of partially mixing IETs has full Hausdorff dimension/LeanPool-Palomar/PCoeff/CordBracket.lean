module

public import PCoeff.CordRate

/-! # The level of the first visit lies strictly above the baseline -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem between (hf : Function.Injective P) (hv : Vacant P (L 0) b)
    (h₁ : ∃ i, P i < L 0-b) (h₂ : ∃ j, L 0 ≤ P j) (hb : 0 < b)
    (he : ∀ i j, P i ≠ L j) (h : ∀ i, scan L (P i) = c*scan P (P i) + s) :
    s < level P L c (L 0) ∧ level P L c (L 0) ≤ s+c := by
  obtain ⟨i,j,ha,hi,hj⟩ := bracket hf hv h₁ h₂ hb
  have hi' := hi.trans (sub_lt_self _ hb)
  have ht : scan P (L 0) = scan P (P i) := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : P u ≤ P i
    · simp [below,hu,hu.trans hi'.le]
    have hv' : ¬ P u ≤ L 0 := by
      intro hg
      rw [ha.2 u (lt_of_not_ge hu) (hg.trans hj)] at hg
      exact he j 0 (le_antisymm hg hj)
    simp [below,hu,hv']
  have h₃ : scan L (P i) < scan L (L 0) := by
    apply Finset.sum_lt_sum (fun u _ ↦ less_scan hi'.le _)
    exact ⟨0,Finset.mem_univ _,by simp [below,hi'.not_ge]⟩
  have h₄ : scan L (L 0) ≤ scan L (P j) := Finset.sum_le_sum fun u _ ↦ less_scan hj _
  rw [level,ht]
  constructor <;> linarith only [congrArg (c * ·) (section_count ha),h i,h j,h₃,h₄]

end Thread

end Hinge

end Prism
end PMix.Fixed
