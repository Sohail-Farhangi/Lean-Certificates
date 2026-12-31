module

public import PCoeff.FirAbsent

/-! # The descendants of an inexpensive family have bounded area -/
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
namespace Fir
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

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}


theorem entry (l : List (Arrow (Fin k))) (i j : Fin k) :
    vector (itinerary l j) i = product ℝ l i j := by
  rw [transported,vector_one]
  rw [mulVec,dotProduct_single,mul_one]

theorem portion (h : Walk p l q) (hw : Widths l x y) (i j : Fin k) :
    y j*pole l j i ≤ x i := by
  obtain ⟨hy,hx⟩ := h.width_iff.mp hw
  have he : pole l j i = product ℝ l i j := by
    rw [← entry,transported,vector_one]; rfl
  rw [he,mul_comm,hx,mulVec,dotProduct]
  exact Finset.single_le_sum (f:=fun m ↦ product ℝ l i m*y m)
    (fun m _ ↦ mul_nonneg (by rw [← entry]; exact counts_nn ..) (hy m).le)
    (Finset.mem_univ j)

theorem share_bound (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hv : ∀ m, 0 < height p z m) (ha : 0 ≤ a)
    (hs : ∀ m ∈ itinerary l j, x m*height p z m ≤ a) :
    y j*height q (undo l z) j ≤ k*a := by
  rw [← Strand.vertical h hp,dotProduct,Finset.mul_sum]
  have hh : (k:ℝ)*a = ∑ _ : Fin k, a := by simp
  rw [hh]
  apply Finset.sum_le_sum
  intro m _
  by_cases he : m ∈ itinerary l j
  · rw [mul_left_comm,mul_comm]
    exact (mul_le_mul_of_nonneg_right (portion h hw m j) (hv m).le).trans (hs m he)
  have hm := Cairn.absent he
  rw [transported,vector_one] at hm
  simp only [pole,hm,mul_zero]
  exact ha

end Fir

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
