module

public import PCoeff.PineAlone

/-! # A competitor is either outside and thin or inside and too tall for one sweep -/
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
namespace Pine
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

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}


theorem contest (hc : Survey T H x z f d R u) (hd : d ≤ T.eps)
    (hz : z ∈ inlet T.row T.L) (hp : Pin H x z f δ)
    (ht : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hh : Bell.Wall T a δ R' u 16 N₀ (widthMap H x) z)
    (hM : M <+: spell H)
    (h : Column T (widthMap H x) z d a u N₀ q M y i)
    (hl : Pier.lit (height q (undo M z)) i d R)
    (hg : |q.jump y i| + d ≤ y i)
    (hy : Poplar.fare k N₀*d ≤ y i)
    (ha : Poplar.toll k N₀ b*u ≤ y i*height q (undo M z) i)
    (h₁ : Poplar.fare k N₀ ≤ B₀) (h₂ : Poplar.toll k N₀ b ≤ B₀) (hB : 1 ≤ B₀)
    (hD : B₀*(2*wallRate T) ≤ D) (hR : k*(2*D) ≤ (Speed.length T.L)⁻¹*R')
    (hR' : 0 ≤ R') (hq : q = orient σ (A++[i]) (B++i::W)) :
    ∃ j, j ≠ i ∧ D*u < y j*height q (undo M z) j ∧ y j < B₀*d ∧
      (j ∈ W → Riding.Spray.radius 16 (y i) (height q (undo M z) i) (q.jump y i)
        < 4*height q (undo M z) j) ∧
      (j ∉ W → y j < d ∧ height q (undo M z) i*y j ≤ 2*(wallRate T*u)) := by
  have he := hc.entrance
  have hu := hc.rate
  have h₃ : B₀ ≤ D := (le_mul_of_one_le_right (zero_le_one.trans hB)
    (show 1 ≤ 2*wallRate T by linarith only [wallRate_large T])).trans hD
  have h₄ : 0 ≤ D := zero_le_one.trans (hB.trans h₃)
  have h₅ : k*(2*(D*u)) ≤ (height T.row z ⬝ᵥ widthMap H x)*(R'*u) := by
    rw [← mul_assoc 2,← mul_assoc (k:ℝ),← mul_assoc _ R' u]
    exact mul_le_mul_of_nonneg_right (hR.trans (mul_le_mul_of_nonneg_right
      (area_normal T.cut T.standard he.wide he.tall).1 hR')) hu
  obtain ⟨j,hj,hj',h₆⟩ := hh.rival hc.exit hz hc.win hc.shift hc.pos h hp ht he
    (mul_nonneg zero_le_two (mul_nonneg h₄ hu)) h₅ le_rfl hq
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hj'
  obtain ⟨o,ho⟩ := h.edge
  have h₇ := alone hc hd hb h.path h.widths hM ho h.gap hy ha hj
    ((mul_le_mul_of_nonneg_right (h₂.trans h₃) hu).trans hj'.le)
  have h₈ := h₇.trans_le (mul_le_mul_of_nonneg_right h₁ hc.pos.le)
  refine ⟨j,hj,hj',h₈,h₆,fun hn ↦ exterior hc h.path h.widths hl hj.symm hq hn hg hB h₈.le ?_⟩
  rw [← mul_assoc 2,← mul_assoc B₀]
  exact (mul_le_mul_of_nonneg_right hD hu).trans_lt hj'

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
