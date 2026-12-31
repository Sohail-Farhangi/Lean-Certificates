module

public import PCoeff.LoomNext
public import PCoeff.LoomSpan
public import PCoeff.LoomFlux

/-! # Excluding extra visits from either closing interval -/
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


theorem less_scan {a b : ℝ} (h : a ≤ b) (t : ℝ) : below a t ≤ below b t := by
  by_cases ht : t ≤ a
  · simp [below,ht,ht.trans h]
  rw [below,ite_eq_right ht,below]
  split <;> norm_num

theorem silence (hd : 0 < d) (he : scan L (t-d) = scan L t)
    (hn : ∀ j, L j ≠ t-d) : Vacant L t d := by
  intro i hi
  have ht := lt_of_le_of_ne hi.1 (hn i).symm
  exact he.not_lt (Finset.sum_lt_sum (fun j _ ↦ less_scan (sub_le_self _ hd.le) _)
    ⟨i,Finset.mem_univ _,by simp [below,ht.not_ge,hi.2.le]⟩)

theorem lone (ho : 0 < b) (ht : s < L 0-b) (hu : L 0 ≤ t)
    (he : scan L t - scan L s = 1) {i : Fin (m+1)} (hi : i ≠ 0) :
    L i ∉ Icc (L 0-b) (L 0) := by
  intro hm
  have h₀ := ht.trans (sub_lt_self _ ho)
  rw [scan,scan,← Finset.sum_sub_distrib] at he
  have hh : (∑ j : Fin (m+1), if j = 0 then (1:ℝ) else 0) <
      ∑ j, (below t (L j) - below s (L j)) := by
    refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩
    · intro j _
      by_cases hj : j = 0
      · subst j; simp [below,hu,h₀.not_ge]
      rw [ite_eq_right hj]
      exact sub_nonneg.mpr (less_scan (h₀.le.trans hu) _)
    simp [below,hi,hm.2.trans hu,(ht.trans_le hm.1).not_ge]
  simp [he] at hh

end Thread

end Hinge

end Prism
end PMix.Fixed
