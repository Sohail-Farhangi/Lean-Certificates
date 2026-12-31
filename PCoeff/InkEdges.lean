module

public import PCoeff.InkBeside

/-! # The extreme nonzero steps in a level path -/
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

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


def LastEdge (U : List (Fin k)) (v : Fin k → ℝ) (j : Fin k) :=
  ∃ A B, U = A ++ j::B ∧ ∀ o ∈ B, v o = 0

def FirstEdge (U : List (Fin k)) (v : Fin k → ℝ) (i : Fin k) :=
  ∃ A B, U = A ++ i::B ∧ ∀ o ∈ A, v o = 0

theorem quiet (hi : o ≠ i) (hj : o ≠ j) (hw : o ≠ w) : delta [i,j] w o = 0 := by
  simp [triple,hi,hj,hw]

theorem edges (hn : U.Nodup) (h : Beside U i w j) :
    FirstEdge U (delta [i,j] w) i ∧ LastEdge U (delta [i,j] w) j := by
  obtain ⟨A,B,rfl,hi,hj⟩ := h
  obtain ⟨C,D,rfl,hi⟩ := List.eq_append_cons_of_mem hi
  obtain ⟨E,T,rfl,hj⟩ := List.eq_append_cons_of_mem hj
  rw [List.append_assoc,List.cons_append] at hn ⊢
  constructor
  · refine ⟨C,D++w::(E++j::T),rfl,fun o ho ↦ quiet ?_ ?_ ?_⟩
    · exact fun he ↦ hn.disjoint ho (by simp [he])
    · exact fun he ↦ hn.disjoint ho (by simp [he])
    exact fun he ↦ hn.disjoint ho (by simp [he])
  · let L := C++i::(D++w::E)
    have he : C ++ i :: (D ++ w :: (E ++ j :: T)) = L ++ j :: T := by simp [L]
    rw [he] at hn ⊢
    refine ⟨L,T,rfl,fun o ho ↦ quiet ?_ ?_ ?_⟩
    · exact fun e ↦ hn.disjoint (show i ∈ L by simp [L]) (by simp [← e,ho])
    · exact fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (e ▸ ho)
    exact fun e ↦ hn.disjoint (show w ∈ L by simp [L]) (by simp [← e,ho])

end Ink

end Hinge

end Prism
end PMix.Fixed
