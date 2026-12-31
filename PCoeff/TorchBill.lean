module

public import PCoeff.TorchTiming

/-! # Cost of subtracting a variable number of turns -/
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


def toll (u v d g : ℝ) := u + (d/g+1)*v

def rate (D : ℝ) := 32*(D⁻¹+2)

theorem toll_pos (hu : 0 < u) (hv : 0 < u₁) (hg : 0 < g) (hd : g ≤ d) :
    0 < toll u u₁ d g := by
  have := hg.trans_le hd
  unfold toll
  positivity

theorem scale_bill (hD : 0 < D) (hu : 0 < u) (hg : 0 < g) (hd : g ≤ d) :
    toll u (D*u) d g * g ≤ (D⁻¹+2)*(D*u)*d := by
  unfold toll
  rw [add_mul,mul_right_comm _ (D*u),add_mul,div_mul_cancel₀ _ hg.ne',one_mul]
  have hh := mul_le_mul_of_nonneg_left hd hu.le
  have he := mul_le_mul_of_nonneg_left hd (mul_pos hD hu).le
  rw [add_mul D⁻¹,← mul_assoc D⁻¹,inv_mul_cancel₀ hD.ne',one_mul]
  linarith only [hh,he]

theorem bill (hD : 0 < D) (hu : 0 < u) (hg : 0 < g) (hd : g ≤ d)
    (hL : 1 ≤ Hinge.size (D*u)) (hb : Hinge.size (D*u) ^ power k * d ≤ b) :
    sizeCost k (Hinge.size (D*u))*toll u (D*u) d g*g ≤
      rate D/Hinge.size (D*u) * (Glow.width (D*u)*b) := by
  have hl := zero_lt_one.trans_le hL
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (scale_bill hD hu hg hd)
    (zero_le_one.trans (cost_ge hL k)))
  rw [Flare.cost,rate,Glow.width]
  have ht := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 32*(D⁻¹+2)*(D*u))
  unfold Flare.power at ht
  rw [pow_add] at ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hl,le_div_iff₀ hl]
  linarith only [ht]

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
