module

public import PCoeff.PoplarPrices

/-! # Bounding the exceptional mass by a constant times the original error -/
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
namespace Poplar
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


def GateAt (Q B E W u d : ℝ) (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x z : Space k) :=
  ∃ q M y i j, M <+: l ∧ Walk p M q ∧ Widths M x y ∧
    Guard (B*d) (Q*u/d) p M x z ∧ little (B*d) y (height q (undo M z)) ≤ E*u ∧
    Ends q i j ∧ i ≠ j ∧ W*d < y i ∧ y i < y j ∧
    Q*u/d < height q (undo M z) i + height q (undo M z) j

theorem Prices.select (hp : Prices T Q₀ b B₀ C₁ E₀ N₀)
    (he : Entrance T (widthMap H x) z) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hf : Wins H u x z f) (hu : 0 ≤ u)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd' : d ≤ T.eps)
    (hc : Riding.Ria.uniform (product ℝ T.R) b)
    (hd : 0 < d) (hw : d ≤ wallRate T*u)
    (h₀ : B₀ ≤ b₁) (h₁ : Poplar.fare k N₀ ≤ b₁) (h₂ : 2*toll k N₀ b ≤ b₁)
    (h : Crossing (B₀*d) (b₁*d) (Q₀*u/d) T.row (spell H) (widthMap H x) z i) :
    GateAt Q₀ B₀ E₀ b₁ u d T.row (spell H) (widthMap H x) z := by
  obtain ⟨q,M,y,j,hM,hq,hy,hg,hj,hn,hb,hi,hh⟩ := h
  refine ⟨q,M,y,i,j,hM,hq,hy,hg,?_,hj,hn,hb,hi,hh⟩
  have hA : d*(Q₀*u/d) = Q₀*u := mul_div_cancel₀ _ hd.ne'
  have hB := hp.bounds hu hd hw
  have hC : Poplar.fare k N₀*d*(Q₀*u/d) ≤ C₁*u := by
    rw [mul_assoc _ d,hA,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.reach' hu
  have hD := (mul_le_mul_of_nonneg_right h₀ hd.le).trans_lt hb
  have hE := (mul_le_mul_of_nonneg_right h₁ hd.le).trans_lt hb
  have ht := zero_le_one.trans hB.time
  have hF : toll k N₀ b*u ≤ y i*(Q₀*u/d/2) := by
    have hQ := (one_le_two.trans (wallRate_large T).le).trans hp.margin
    have h₃ : 0 ≤ b₁ := (zero_le_two.trans hp.width).trans h₀
    have h₄ := mul_le_mul_of_nonneg_right hb.le ht
    rw [mul_assoc b₁,hA] at h₄
    linarith only [mul_le_mul_of_nonneg_right h₂ hu,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu hQ) h₃,h₄]
  have hG := hF.trans (mul_le_mul_of_nonneg_right hi.le (by positivity))
  have ht' := mul_nonneg (zero_le_two.trans ((wallRate_large T).le.trans hp.height)) hu
  refine (early he hr hx hf hu hs hd' hc hC (mul_le_mul_of_nonneg_right hp.first hu)
    hq hy hM hj hn hD (hD.trans hi) hE.le (hE.trans hi).le hF hG hh hg hB ht').le.trans ?_
  rw [← mul_assoc (Bank.costFactor k),mul_assoc _ d,hA]
  linarith only [mul_le_mul_of_nonneg_right hp.cost hu]

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
