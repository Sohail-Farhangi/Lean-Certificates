module

public import PCoeff.InkUnit

/-! # Classifying the order of the three active letters -/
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


theorem triple (i j w : Fin k) :
    delta [i,j] w = Pi.single i 1 + Pi.single j 1 - Pi.single w 1 := by
  rw [delta,cons_vector,vector_one,vector_one]

theorem split (hn : U.Nodup) (hf : ∀ i, i ∈ U)
    (h : position U (delta [i,j] w) w = 1) (hi : i ≠ w) (hj : j ≠ w) :
    Beside U i w j ∨ Beside U j w i := by
  obtain ⟨A,B,rfl,hw⟩ := List.eq_append_cons_of_mem (hf w)
  rw [triple,position_sub,position_add,unit_pos hn (hf i),unit_pos hn (hf j),
    unit_pos hn (hf w),ite_eq_right hw] at h
  by_cases h₁ : i ∈ A
  · have h₂ : j ∉ A := by
      intro h₂
      norm_num [h₁,h₂] at h
    exact Or.inl ⟨A,B,rfl,h₁,(List.mem_cons.mp ((List.mem_append.mp (hf j)).resolve_left h₂)).resolve_left hj⟩
  have h₂ : j ∈ A := by
    by_contra h₂
    norm_num [h₁,h₂] at h
  exact Or.inr ⟨A,B,rfl,h₂,(List.mem_cons.mp ((List.mem_append.mp (hf i)).resolve_left h₁)).resolve_left hi⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
