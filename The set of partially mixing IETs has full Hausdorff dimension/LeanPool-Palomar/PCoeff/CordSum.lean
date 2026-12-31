module

public import PCoeff.CordRate

/-! # A finite change-of-variable identity for cumulative signed counts -/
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


open Finset

def acc (Y f : α → ℝ) (t : ℝ) := ∑ i, if Y i ≤ t then f i else 0

theorem integrate (hy : Function.Injective Y)
    (hd : ∀ i ∈ D', ∀ j, Y j ≤ Y i → j ∈ D')
    (he : ∀ i, g i = φ (acc Y f (Y i)) - φ (acc Y f (Y i) - f i)) :
    ∑ i ∈ D', g i = φ (∑ i ∈ D', f i) - φ 0 := by
  revert hd
  refine Finset.strongInductionOn D' ?_
  · intro D ih hd
    by_cases hn : D.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image D Y hn
      have hh : acc Y f (Y i) = ∑ j ∈ D, f j := by
        rw [acc,← sum_filter]
        congr 1
        ext j
        simp only [mem_filter,Finset.mem_univ,true_and]
        exact ⟨hd i hi _,hm j⟩
      have h' : ∀ a ∈ D.erase i, ∀ b, Y b ≤ Y a → b ∈ D.erase i := by
        intro a ha b hb
        obtain ⟨ha,ha'⟩ := mem_erase.mp ha
        refine mem_erase.mpr ⟨?_,hd a ha' b hb⟩
        rintro rfl
        exact ha (hy (le_antisymm (hm a ha') hb))
      have hv := ih _ (erase_ssubset hi) h'
      rw [← sum_erase_add _ g hi,hv,he,hh,← sum_erase_add _ f hi,add_sub_cancel_right]
      ring
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp

end Thread

end Hinge

end Prism
end PMix.Fixed
