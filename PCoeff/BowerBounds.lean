module

public import PCoeff.BowerTerms

/-! # Fitting the column bounds to the two independent scales -/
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
namespace Bower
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


theorem Terms.bounds (h : Terms T B₀ Q₀ U₀ A₂ E₂ R N₀)
    (hs : Stage T Q₀ U₀ A₂ E₂ a u N₀) (hd : 0 < d) (hw : d ≤ wallRate T*u) :
    Bounds T d u a (B₀*d) (Q₀*u/d) (U₀*u) N₀ := by
  have h₀ : d*(Q₀*u/d) = Q₀*u := mul_div_cancel₀ _ hd.ne'
  refine ⟨hd,le_mul_of_one_le_left hd.le h.width,?_,
    (one_le_div hd).mpr (hw.trans (mul_le_mul_of_nonneg_right h.margin hs.1.le)),
    ?_,?_,mul_le_mul_of_nonneg_right h.height hs.1.le⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.jump hd.le
  · rw [mul_assoc _ d,h₀,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.broad hs.1.le
  rw [mul_assoc _ d,h₀]
  exact hs.2.1

theorem Terms.expenses (h : Terms T B₀ Q₀ U₀ A₂ E₂ R N₀)
    (hu : 0 ≤ u) (hd : 0 < d) :
    k*(U₀*u) + (Bank.costFactor k*(B₀*d)*(Q₀*u/d) + k*(2*(wallRate T*u))) ≤ E₂*u := by
  have h₀ : d*(Q₀*u/d) = Q₀*u := mul_div_cancel₀ _ hd.ne'
  rw [← mul_assoc (Bank.costFactor k),mul_assoc _ d,h₀]
  linarith only [mul_le_mul_of_nonneg_right h.expense hu]

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
