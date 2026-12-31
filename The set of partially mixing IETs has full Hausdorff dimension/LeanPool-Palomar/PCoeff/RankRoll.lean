module

public import PCoeff.RankMarch

/-! # Sorting after a single negative displacement -/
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


theorem March.bounds (h : March T P d) (hd : 0 ≤ d) (j : Fin (n+1)) :
    T (P j) ≤ P (finRotate _ j) ∧ P (finRotate _ j) - d ≤ T (P j) := by
  induction j using Fin.lastCases with
  | last => rw [wrapping,h.2]; exact ⟨sub_le_self _ hd,le_rfl⟩
  | cast i => rw [following,h.1]; exact ⟨le_rfl,sub_le_self _ hd⟩

theorem March.order (h : March T P d) (hg : Gap P a) (hd : 0 ≤ d) (ha : d < a)
    (i j : Fin (n+1)) :
    T (P i) < T (P j) ↔ P (finRotate _ i) < P (finRotate _ j) := by
  have h₀ (l m : Fin (n+1)) (hl : P (finRotate _ l) < P (finRotate _ m)) :
      T (P l) < T (P m) := by
    have hh := hg _ _ (ne_of_apply_ne P hl.ne)
    rw [abs_of_nonpos (sub_nonpos.mpr hl.le)] at hh
    linarith only [hh,ha,(h.bounds hd l).1,(h.bounds hd m).2]
  refine ⟨fun hi ↦ ?_,h₀ _ _⟩
  by_contra! hn
  rcases hn.eq_or_lt with e|e
  · have he := (finRotate _).injective (hg.inj (hd.trans_lt ha) e)
    exact hi.ne (by rw [he])
  exact hi.not_ge (h₀ _ _ e).le

theorem March.out_inj (h : March T P d) (hg : Gap P a) (hd : 0 ≤ d) (ha : d < a) :
    Function.Injective (T ∘ P) := by
  intro i j he
  exact (finRotate _).injective (hg.inj (hd.trans_lt ha) (by
    rcases lt_trichotomy (P (finRotate _ i)) (P (finRotate _ j)) with g|g|g
    · exact ((h.order hg hd ha _ _ |>.mpr g).ne he).elim
    · exact g
    exact ((h.order hg hd ha _ _ |>.mpr g).ne he.symm).elim))

end Rank

end Hinge

end Prism
end PMix.Fixed
