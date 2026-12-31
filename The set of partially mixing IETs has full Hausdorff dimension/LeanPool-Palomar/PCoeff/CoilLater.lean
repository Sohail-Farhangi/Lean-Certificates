module

public import PCoeff.CoilNormal
public import PCoeff.LoftUnit

/-! # Cancellation at a common cut -/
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

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}


theorem pos_later (h : i ∉ A) (B : List (Fin k)) (v : Fin k → ℝ) :
    position (A++B) v i = spanLen A v + position B v i := by
  induction A with
  | nil => simp [spanLen]
  | cons j A ih =>
    obtain ⟨he,ha⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [List.cons_append,position,ite_eq_right he,ih ha]
    simp [spanLen,add_assoc]

theorem zero_span (h : ∀ i ∈ A, v i = 0) : spanLen A v = 0 := by
  induction A with
  | nil => simp [spanLen]
  | cons j A ih =>
    rw [show spanLen (j::A) v = v j + spanLen A v by simp [spanLen],
      h j List.mem_cons_self,ih (fun i hi ↦ h i (List.mem_cons_of_mem _ hi)),zero_add]

end Coil
end Hinge
end Prism
end PMix.Fixed
