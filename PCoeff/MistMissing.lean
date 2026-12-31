module

public import PCoeff.MistBase

/-! # A prefix contributes its missing length -/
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


theorem head_deficit (hd : 0 ≤ d) (hx : 0 < x i) (G : Set ℝ) :
    min (x i) d ≤ headMass G A x i d + share Gᶜ (piece A x i) := by
  have h₁ := piece_finite Gᶜ i A x
  have h₂ : volume (G ∩ frontPart A x i d) ≠ ∞ :=
    measure_ne_top_of_subset (Set.inter_subset_inter_right G Set.inter_subset_left)
      (piece_finite G i A x)
  have hm : volume.real (frontPart A x i d) = min (x i) d := by
    have hh := head_full (A:=A) (G:=univ) (subset_univ _) hx hd
    rwa [headMass,share,univ_inter] at hh
  have ht : frontPart A x i d ⊆ (G ∩ frontPart A x i d) ∪ Gᶜ ∩ piece A x i := by
    intro t h
    by_cases hg : t ∈ G
    · exact Or.inl ⟨hg,h⟩
    exact Or.inr ⟨hg,h.1⟩
  exact hm.ge.trans ((measureReal_mono ht (measure_union_lt_top h₂.lt_top h₁.lt_top).ne).trans
    (measureReal_union_le _ _))

theorem two_le {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    {i j : α} (h : i ≠ j) : f i + f j ≤ ∑ m, f m := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  gcongr
  exact Finset.single_le_sum (f:=f) (fun n _ ↦ hf n)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ i⟩)

end Strand

end Hinge

end Prism
end PMix.Fixed
