module

public import PCoeff.InkEdges

/-! # Moving an inactive letter does not change the last active label -/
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


def trace (v : Fin k → ℝ) (A : List (Fin k)) := A.filter fun j ↦ decide (v j ≠ 0)

theorem mark (hi : v i ≠ 0) :
    LastEdge A v i ↔ ∃ L, trace v A = L ++ [i] := by
  induction A using List.reverseRecOn with
  | nil =>
    simp [LastEdge,trace]
  | append_singleton A j ih =>
    by_cases hj : v j = 0
    · have he : trace v (A++[j]) = trace v A := by simp [trace,hj]
      rw [he,← ih]
      constructor
      · rintro ⟨B,C,he,hc⟩
        induction C using List.reverseRecOn with
        | nil =>
          have := (List.append_inj_right' he (by rfl))
          simp only [List.cons.injEq] at this
          exact (hi (by rw [← this.1]; exact hj)).elim
        | append_singleton C o _ =>
          rw [← List.cons_append,← List.append_assoc] at he
          exact ⟨B,C,List.append_inj_left' he (by rfl),
            fun u hu ↦ hc u (List.mem_append_left _ hu)⟩
      · rintro ⟨B,C,he,hc⟩
        refine ⟨B,C++[j],by simp [he],?_⟩
        intro o ho
        rcases List.mem_append.mp ho with ho|ho
        · exact hc _ ho
        obtain rfl := List.mem_singleton.mp ho
        exact hj
    have he : trace v (A++[j]) = trace v A ++ [j] := by simp [trace,hj]
    rw [he]
    constructor
    · rintro ⟨B,C,h,hc⟩
      induction C using List.reverseRecOn with
      | nil => exact ⟨_,congrArg (trace v A ++ ·) (List.append_inj_right' h (by rfl))⟩
      | append_singleton C o _ =>
        rw [← List.cons_append,← List.append_assoc] at h
        have hh := List.append_inj_right' h (by rfl)
        exact (hj (hc _ (List.mem_append_right _ (hh.symm ▸ List.mem_cons_self)))).elim
    · rintro ⟨L,h⟩
      exact ⟨A,[],congrArg (A ++ ·) (List.append_inj_right' h (by rfl)),by simp⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
