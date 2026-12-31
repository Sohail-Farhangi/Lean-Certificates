module

public import PCoeff.TorchTight

/-! # Converting the product estimate into both required error bounds -/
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
namespace Torch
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


theorem fit (hD : 0 < D) (hu : 0 < u) (hg : 0 < g) (hd : g ≤ d)
    (hL : 1 ≤ Hinge.size (D*u)) (hb : Hinge.size (D*u) ^ Flare.power k * d ≤ b)
    (hm : Glow.width (D*u) * b ≤ g)
    (ht : Tight T (rate D/Hinge.size (D*u))) :
    Affordable T (D*u) (toll u (D*u) d g) g b ∧
    wallRate T*toll u (D*u) d g < minimum T ∧ toll u (D*u) d g < 1 := by
  obtain ⟨hc,hc₁,hc₂,hc₃,hc₄⟩ := ht
  have h₀ := toll_pos hu (mul_pos hD hu) hg hd
  have ha := bill hD hu hg hd hL hb
  have hv := le_of_mul_le_mul_right (ha.trans (mul_le_mul_of_nonneg_left hm hc.le)) hg
  have hv' := (le_mul_of_one_le_left h₀.le (cost_ge hL k)).trans hv
  have hw := zero_lt_two.trans (wallRate_large T)
  refine ⟨⟨?_,?_⟩,(mul_le_mul_of_nonneg_left hv' hw.le).trans_lt hc₂,hv'.trans_lt hc₁⟩
  · have h₁ := zero_lt_one.trans_le (ample' T)
    have h₂ := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ k*(2*wallRate T*amp T) by positivity)
    linarith only [hc₃,h₂]
  have H' := mul_nonneg (zero_le_one.trans (ample' T)) (price' T).le
  have h₁ := mul_le_mul_of_nonneg_left ha H'
  have h₂ := mul_le_mul_of_nonneg_right hc₄
    (show 0 ≤ Glow.width (D*u) * b from
      mul_nonneg (div_nonneg (mul_pos hD hu).le (zero_le_one.trans hL))
        ((mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (hg.le.trans hd)).trans hb))
  linarith only [h₁,h₂]

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
