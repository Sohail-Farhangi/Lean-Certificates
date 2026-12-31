module

public import PCoeff.SparkLeader

/-! # The area occupied by the principal column in a light chart -/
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


theorem half (hx : ∀ m, 0 < x m) (hz : z ∈ cone p) (hδ : 0 ≤ δ)
    (hδ' : k*δ ≤ 1) (hl : Light p i C δ x z) :
    height p z ⬝ᵥ x ≤ 2 * (x i * height p z i) := by
  let S := Finset.univ.erase i
  have hp := mul_nonneg (height_nn hz i) (hx i).le
  have ht (m) (hm : m ∈ S) : height p z m*x m ≤ δ*(height p z i*x i) := by
    have hv : height p z m ≤ total p z := by
      rw [total_eq]
      exact Finset.single_le_sum (fun n _ ↦ height_nn hz n) (Finset.mem_univ m)
    exact (mul_le_mul_of_nonneg_right hv (hx m).le).trans (hl.2.2 m (Finset.mem_erase.mp hm).1)
  have hs : (S.card:ℝ)*δ ≤ 1 := by
    have hn : (S.card:ℝ) ≤ k := by exact_mod_cast (show S.card ≤ k by simpa using Finset.card_le_univ S)
    exact (mul_le_mul_of_nonneg_right hn hδ).trans hδ'
  have hh := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at hh
  have he := hh.trans (mul_le_of_le_one_left hp hs)
  rw [dotProduct,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  change (∑ m ∈ S, height p z m*x m) + height p z i*x i ≤ _
  linarith only [he]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
