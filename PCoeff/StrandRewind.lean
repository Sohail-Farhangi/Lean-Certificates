module

public import PCoeff.StrandMove

/-! # Rewinding a constant-winner run to its first cut -/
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


def Initial (l : List (Arrow (Fin k))) (w : Fin k) : Prop :=
  ∀ M e, l = M ++ [e] → e.winner ≠ w

theorem rewind (h : Walk p l q) (hw : Widths l x X) (ht : Ends q w i) :
    ∃ r M y j, M <+: l ∧ Walk p M r ∧ Widths M x y ∧ Ends r w j ∧
      Initial M w ∧ pole M w = pole l w ∧ X w ≤ y w := by
  induction l using List.reverseRecOn generalizing q X i with
  | nil => exact ⟨_,[],_,_,List.prefix_rfl,h,hw,ht,by simp [Initial],rfl,le_rfl⟩
  | append_singleton M e ih =>
    by_cases he : e.winner = w
    · subst w
      obtain ⟨r,hr,hs⟩ := reverse_split h
      cases hs with
      | cons he hg =>
        cases hg
        obtain ⟨r',N,y,j,hN,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih hr (front hr he hw) he.ends
        have hx := (h.width_iff.mp hw).1
        refine ⟨r',N,y,j,hN.trans ⟨[e],rfl⟩,h₁,h₂,h₃,h₄,h₅.trans (snoc he M),?_⟩
        rw [Arrow.mul_winner] at h₆
        exact (le_add_of_nonneg_right (hx _).le).trans h₆
    refine ⟨_,_,_,_,List.prefix_rfl,h,hw,ht,?_,rfl,le_rfl⟩
    intro N f h
    obtain rfl := PMix.Rauzy.last_eq h
    exact he

end Strand

end Hinge

end Prism
end PMix.Fixed
