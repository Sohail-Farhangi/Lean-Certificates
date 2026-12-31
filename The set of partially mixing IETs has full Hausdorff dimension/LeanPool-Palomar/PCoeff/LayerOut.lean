module

public import PCoeff.RankLoop

/-! # The ordered lists change only inside the closing interval -/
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

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}


theorem outside (h₀ : ∀ i, h i ≤ g i)
    (hs : ∀ t ∉ Ico b a, ∑ i, below t (h i) = ∑ i, below t (g i))
    (i : Fin n) (hi : g i ∉ Icc b a) : h i = g i := by
  by_contra he
  have hlt := lt_of_le_of_ne (h₀ i) he
  obtain ⟨t,ht,hh,hg⟩ : ∃ t ∉ Ico b a, h i ≤ t ∧ t < g i := by
    rcases not_and_or.mp (show ¬ (b ≤ g i ∧ g i ≤ a) from hi) with hn|hn
    · exact ⟨h i,fun hh ↦ hn (hh.1.trans hlt.le),le_rfl,hlt⟩
    exact ⟨max a (h i),fun hh ↦ hh.2.not_ge (le_max_left _ _),le_max_right _ _,
      max_lt (not_le.mp hn) hlt⟩
  apply (hs t ht).not_gt
  refine Finset.sum_lt_sum (fun j _ ↦ below_anti t (h₀ j)) ⟨i,mem_univ _,?_⟩
  simp [below,hh,hg.not_ge]

theorem March.sum_eq (h : March T L b) (hd : 0 ≤ b) (t : ℝ) (ht : t ∉ Ico (L 0-b) (L 0)) :
    ∑ i, below t (T (L i)) = ∑ i, below t (L i) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i ↦ below t (L i)),h.2,add_comm]
  have he : L 0 - b ≤ t ↔ L 0 ≤ t :=
    ⟨fun he ↦ le_of_not_gt fun hlt ↦ ht ⟨he,hlt⟩,fun he ↦ (sub_le_self _ hd).trans he⟩
  simp only [h.1,below,he]

end Rank

end Hinge

end Prism
end PMix.Fixed
