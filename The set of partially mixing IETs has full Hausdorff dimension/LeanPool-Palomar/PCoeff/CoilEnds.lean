module

public import PCoeff.CoilPrefix

/-! # Reading the unfinished rows from the right -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


theorem peel (h : A ≠ []) : ∃ B i, A = B ++ [i] := by
  induction A using List.reverseRecOn with
  | nil => contradiction
  | append_singleton B i _ => exact ⟨B,i,rfl⟩

theorem Prefix.ends (h : Prefix r a b n X Y A B) (hn : 0 < n) :
    (∃ i C D, A = C ++ [i] ∧ B = D ++ [i]) ∨
      ∃ i j C D L R, A = C ++ j :: (L ++ [i]) ∧ B = D ++ i :: (R ++ [j]) := by
  obtain ⟨A',i,rfl⟩ := peel
    (show A ≠ [] by intro h₀; have := h.2.1; simp [h₀] at this; omega)
  obtain ⟨B',j,rfl⟩ := peel
    (show B ≠ [] by intro h₀; have := h.perm.length_eq; simp [h₀] at this)
  by_cases he : i = j
  · exact .inl ⟨i,A',B',rfl,by rw [he]⟩
  have hi := h.perm.mem_iff.mp (show i ∈ A' ++ [i] by simp)
  have hj := h.perm.mem_iff.mpr (show j ∈ B' ++ [j] by simp)
  simp only [List.mem_append,List.mem_singleton,he,Ne.symm he,or_false] at hi hj
  obtain ⟨C,L,rfl⟩ := List.append_of_mem hj
  obtain ⟨D,R,rfl⟩ := List.append_of_mem hi
  exact .inr ⟨i,j,C,D,L,R,by simp,by simp⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
