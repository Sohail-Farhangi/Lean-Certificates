module

public import PCoeff.BarSquare
public import PCoeff.HingeRotate

/-! # Relabelling the levels of a vector in the height kernel -/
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


theorem path (h : A.Nodup)
    (he : ∀ j ∈ A, y j = F' (a + position A x j + x j) - F' (a + position A x j)) :
    spanLen A y = F' (a + spanLen A x) - F' a ∧
    ∀ j ∈ A, position A y j = F' (a + position A x j) - F' a := by
  induction A generalizing a with
  | nil => simp [spanLen]
  | cons i A ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    have hi := he i List.mem_cons_self
    simp only [position,ite_true,add_zero] at hi
    obtain ⟨ht,hp⟩ := ih (a:=a+x i) h₂ (fun j hj ↦ by
      have hn : j ≠ i := fun e ↦ h₁ (e ▸ hj)
      simpa only [position,ite_eq_right hn,add_assoc] using he j (List.mem_cons_of_mem _ hj))
    constructor
    · rw [show spanLen (i::A) y = y i + spanLen A y by simp [spanLen],
        show spanLen (i::A) x = x i + spanLen A x by simp [spanLen],hi,ht,← add_assoc]
      ring
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · simp [position]
    have hn : j ≠ i := fun e ↦ h₁ (e ▸ hj)
    simp only [position,ite_eq_right hn,hi,hp j hj,add_assoc]
    ring

end Ink

end Hinge

end Prism
end PMix.Fixed
