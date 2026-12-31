module

public import PCoeff.CoilTest

/-! # Reading the finite terminal lengths -/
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


theorem len3 (h : U.length = 3) : ∃ v0 v1 v2, U = [v0,v1,v2] := by
  cases U with
  | nil => simp at h
  | cons v0 U =>
    cases U with
    | nil => simp at h
    | cons v1 U =>
      cases U with
      | nil => simp at h
      | cons v2 U =>
        have he : U = [] := List.length_eq_zero_iff.mp (by simpa using h)
        exact ⟨v0,v1,v2,by rw [he]⟩

theorem len5 (h : U.length = 5) : ∃ v0 v1 v2 v3 v4, U = [v0,v1,v2,v3,v4] := by
  cases U with
  | nil => simp at h
  | cons v0 U =>
    cases U with
    | nil => simp at h
    | cons v1 U =>
      cases U with
      | nil => simp at h
      | cons v2 U =>
        cases U with
        | nil => simp at h
        | cons v3 U =>
          cases U with
          | nil => simp at h
          | cons v4 U =>
            have he : U = [] := List.length_eq_zero_iff.mp (by simpa using h)
            exact ⟨v0,v1,v2,v3,v4,by rw [he]⟩

theorem len7 (h : U.length = 7) : ∃ v0 v1 v2 v3 v4 v5 v6, U = [v0,v1,v2,v3,v4,v5,v6] := by
  cases U with
  | nil => simp at h
  | cons v0 U =>
    cases U with
    | nil => simp at h
    | cons v1 U =>
      cases U with
      | nil => simp at h
      | cons v2 U =>
        cases U with
        | nil => simp at h
        | cons v3 U =>
          cases U with
          | nil => simp at h
          | cons v4 U =>
            cases U with
            | nil => simp at h
            | cons v5 U =>
              cases U with
              | nil => simp at h
              | cons v6 U =>
                have he : U = [] := List.length_eq_zero_iff.mp (by simpa using h)
                exact ⟨v0,v1,v2,v3,v4,v5,v6,by rw [he]⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
