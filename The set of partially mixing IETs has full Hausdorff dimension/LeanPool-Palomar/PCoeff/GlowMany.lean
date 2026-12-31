module

public import PCoeff.GlowPass
public import PCoeff.BasinNarrow

/-! # The two-label limit at a cut with widths above the displacement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


theorem outsider (hk : 3 ≤ k) (i j : Fin k) : ∃ m : Fin k, m ≠ i ∧ m ≠ j := by
  by_contra! h
  have hh : (Finset.univ : Finset (Fin k)) ⊆ {i,j} := by
    intro m _
    by_cases hm : m = i
    · simp [hm]
    simp [h _ hm]
  have ht := (Finset.card_le_card hh).trans (Finset.card_insert_le ..)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at ht
  omega

theorem too_many (ht : RowCosts q Y v d b) (hz : v ∈ cone q) (hd : 0 ≤ d)
    (hw : ∀ j, d ≤ Y j) (hi : 2*b < height q v i*d) (hj : 2*b < height q v j*d)
    (hm : 2*b < height q v m*d) (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) : False := by
  have h₁ := ht i j hij
  have h₂ := ht m i hmi
  have h₃ := ht m j hmj
  simp only [min_eq_right (hw _),add_sub_cancel_right] at h₁ h₂ h₃
  exact hm.not_ge (h₁.three h₂ h₃ le_rfl hz hd hi hj)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
