module

public import PCoeff.BowerTerms

/-! # Choosing fixed thresholds for the two-column alternative -/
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


theorem terms (hk : 4 ≤ k) (T : Shining π) (hB : 1 ≤ B₀)
    (hQ : wallRate T ≤ Q₀) (hN : k*B₀ ≤ N₀)
    (hU : wallRate T ≤ U₀) (hU' : 16*need N₀*Q₀ ≤ U₀) :
    ∃ A E R, Terms T B₀ Q₀ U₀ A E R N₀ := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ := zero_lt_one.trans_le hk'
  have hp := fee_pos T.cut
  let E := k*U₀ + (Bank.costFactor k*B₀*Q₀ + k*(2*wallRate T)) + 1
  have hw := zero_lt_two.trans (wallRate_large T)
  have h₀ := hw.trans_le hQ
  have h₁ := hw.trans_le hU
  have h₂ := zero_lt_one.trans_le hB
  have he : 0 < E := by unfold E Bank.costFactor; positivity
  refine ⟨(Speed.length T.L)⁻¹/2/k,E,max 1 (k*(2*E)/(Speed.length T.L)⁻¹),
    hk',hB,hQ,hU,by positivity,?_,he,le_add_of_nonneg_right zero_le_one,
    hN,hU',le_max_left _ _,?_⟩
  · rw [mul_div_cancel₀ _ hk₀.ne']
    linarith only [hp]
  rw [mul_comm _ (max _ _)]
  exact (div_le_iff₀ hp).mp (le_max_right _ _)

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
