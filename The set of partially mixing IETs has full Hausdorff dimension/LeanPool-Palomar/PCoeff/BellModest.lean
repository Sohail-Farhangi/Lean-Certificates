module

public import PCoeff.RimeDepth
public import PCoeff.BellLocal
public import PCoeff.TorchFit

/-! # Controlling the accumulated comparison error with a lower bound on the gap -/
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

theorem modest (hD : 0 < D) (hu : 0 < u) (hg : 0 < g) (hd : g ≤ d)
    (hL : 1 ≤ Hinge.size (D*u)) (hb : d ≤ b)
    (hl : Rime.depth (Flare.power k) (D*u) * b ≤ g) :
    sizeCost k (Hinge.size (D*u)) * toll u (D*u) d g ≤ Torch.rate D/Hinge.size (D*u) := by
  have h₀ := zero_lt_one.trans_le hL
  have hh := hg.trans_le hd
  apply le_of_mul_le_mul_right _ hg
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (scale_bill hD hu hg hd)
    (zero_le_one.trans (cost_ge hL k)))
  rw [div_mul_eq_mul_div,le_div_iff₀ h₀,Flare.cost,Torch.rate]
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (show 15*k+1 ≤ Flare.power k by unfold Flare.power; omega))
    (show 0 ≤ D*u*d by positivity)
  have hv : Hinge.size (D*u) ^ (15*k+1) * (D*u*d) ≤ g := by
    apply ht.trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hl
  rw [pow_succ] at hv
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 32*(D⁻¹+2) by positivity)]

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
