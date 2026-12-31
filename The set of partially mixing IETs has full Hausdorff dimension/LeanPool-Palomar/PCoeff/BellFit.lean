module

public import PCoeff.BellModest

/-! # Separate bounds for the error and the residual displacement -/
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
namespace Bell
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


open Torch

theorem fit (hD : 1 ≤ D) (hu : 0 < u) (hg : 0 < g) (hd : g ≤ d)
    (hL : 1 ≤ Hinge.size (D*u)) (hb : d ≤ b)
    (hl : Rime.depth (Flare.power k) (D*u) * b ≤ g)
    (hw : Hinge.size (D*u) ^ Flare.power k * g ≤ b)
    (ht : Tight T (Torch.rate D/Hinge.size (D*u))) :
    (sizeCost k (Hinge.size (D*u)) * (amp T * (tariff' T * (2*u) * g)) ≤ Glow.width (D*u)*b) ∧
    k*(2*(wallRate T*toll u (D*u) d g)*(sizeCost k (Hinge.size (D*u))*amp T)) < T.eps ∧
    wallRate T*toll u (D*u) d g < minimum T ∧ toll u (D*u) d g < 1 := by
  obtain ⟨hc,hc₁,hc₂,hc₃,hc₄⟩ := ht
  have hd' := zero_lt_one.trans_le hD
  have h₀ := toll_pos hu (mul_pos hd' hu) hg hd
  have hv := Bell.modest hd' hu hg hd hL hb hl
  have hv' := (le_mul_of_one_le_left h₀.le (cost_ge hL k)).trans hv
  have h₁ := zero_lt_two.trans (wallRate_large T)
  have h₂ := zero_lt_one.trans_le (ample' T)
  refine ⟨?_,?_,(mul_le_mul_of_nonneg_left hv' h₁.le).trans_lt hc₂,hv'.trans_lt hc₁⟩
  · have hu' : 2*u ≤ toll u (D*u) g g := by
      rw [Torch.toll,div_self hg.ne']
      linarith only [hu,le_mul_of_one_le_left hu.le hD]
    have ha := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (zero_le_one.trans (cost_ge hL k))) hg.le).trans
      (Torch.bill hd' hu hg le_rfl hL hw)
    have hp := mul_nonneg h₂.le (price' T).le
    have h₃ := mul_le_mul_of_nonneg_left ha hp
    have h₄ := mul_le_mul_of_nonneg_right hc₄
      (show 0 ≤ Glow.width (D*u)*b from mul_nonneg
        (div_nonneg (mul_pos hd' hu).le (zero_le_one.trans hL)) ((hg.le.trans hd).trans hb))
    linarith only [h₃,h₄]
  have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ k*(2*wallRate T*amp T) by positivity)
  linarith only [hc₃,hh]

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
