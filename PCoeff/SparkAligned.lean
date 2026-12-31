module

public import PCoeff.SparkFinance

/-! # Aligning the signs in the nearest multiple reduction -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Spark
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem aligned (x f v : Space k) (n₁ : ℕ) :
    ∃ w : Space k, Riding.Rill.Blend 1 n₁ f v w ∧
      |x ⬝ᵥ w| = |(|x ⬝ᵥ f| - n₁*|x ⬝ᵥ v|)| := by
  rcases le_total 0 (x ⬝ᵥ f) with h|h <;> rcases le_total 0 (x ⬝ᵥ v) with hv|hv
  · refine ⟨(1:ℝ) • f - (n₁:ℝ) • v,.inr (by rw [Nat.cast_one]),?_⟩
    rw [abs_of_nonneg h,abs_of_nonneg hv,one_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  · refine ⟨(1:ℝ) • f + (n₁:ℝ) • v,.inl (by rw [Nat.cast_one]),?_⟩
    rw [abs_of_nonneg h,abs_of_nonpos hv,one_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,
      mul_neg,sub_neg_eq_add]
  · refine ⟨(1:ℝ) • f + (n₁:ℝ) • v,.inl (by rw [Nat.cast_one]),?_⟩
    rw [abs_of_nonpos h,abs_of_nonneg hv,one_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,
      show -(x ⬝ᵥ f)-n₁*(x ⬝ᵥ v) = -(x ⬝ᵥ f+n₁*(x ⬝ᵥ v)) by ring,abs_neg]
  refine ⟨(1:ℝ) • f - (n₁:ℝ) • v,.inr (by rw [Nat.cast_one]),?_⟩
  rw [abs_of_nonpos h,abs_of_nonpos hv,one_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    mul_neg,sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
