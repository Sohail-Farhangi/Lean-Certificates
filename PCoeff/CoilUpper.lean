module

public import PCoeff.LoftSplit
public import PCoeff.CoilAlign

/-! # An oriented splitting of the height form -/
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

open PMix.Fixed.RankBand.Relay PMix.Window


def upper (p : Rows (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ max (form p i j) 0

theorem upper_split (hp : p.Valid) : Loft.Split p (upper p) := by
  have hu (i j) : form p j i = -form p i j := congrFun (congrFun (skew hp) i) j
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [upper,Matrix.sub_apply,transpose_apply,of_apply,hu i j]
    rcases le_total (form p i j) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · intro i
    simp [upper,show form p i i = 0 by linarith only [hu i i]]
  intro i j
  simp only [upper,of_apply]
  rcases max_choice (form p i j) 0 with he|he
  · rw [he,basis_form]
    obtain ⟨a,h⟩ := Absolute.Frame.grid_height p (Absolute.Frame.vector_grid [i])
    rw [Traverse.Region.vector_one] at h
    exact ⟨a j,congrFun h j⟩
  exact ⟨0,by simpa using he⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
