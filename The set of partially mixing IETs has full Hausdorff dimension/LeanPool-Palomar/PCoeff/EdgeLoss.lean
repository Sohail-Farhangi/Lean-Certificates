module

public import PCoeff.EdgeInset

/-! # A boundary strip at most one displacement wide -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem piece_finite (G : Set ℝ) (i : Fin k) (L : List (Fin k)) (x : Fin k → ℝ) :
    volume (G ∩ piece L x i) ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_right (by simp [piece])

theorem inset_bound (G : Set ℝ) (i : Fin k) (L : List (Fin k)) (x : Fin k → ℝ) (s : ℝ) :
    share G (inset L x i s) ≤ share G (piece L x i) ∧
    share G (piece L x i) ≤ share G (inset L x i s) + |s| := by
  refine ⟨measureReal_mono (Set.inter_subset_inter (Set.Subset.refl G) inset_piece) (piece_finite _ _ _ _),?_⟩
  let J := Set.Ico (position L x i) (position L x i + |s|)
  have hm : volume.real J = |s| := by
    simp [J,measureReal_def,Real.volume_Ico]
  have hs : G ∩ piece L x i ⊆ (G ∩ inset L x i s) ∪ J := by
    rintro t ⟨hg,ht⟩
    rcases le_or_gt (position L x i + |s|) t with h | h
    · exact Or.inl ⟨hg,h,ht.2⟩
    exact Or.inr ⟨ht.1,h⟩
  have h₁ : volume (G ∩ inset L x i s) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_right (by simp [inset])
  have h₂ : volume J ≠ ∞ := by simp [J]
  refine (measureReal_mono hs (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans ?_
  exact (measureReal_union_le _ _).trans_eq (congrArg (_ + ·) hm)

end Edge

end PMix.Fixed
