module

public import PCoeff.CircuitBottom
public import PCoeff.TorchCouple

/-! # No width allowance on the row ending in the broad column -/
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


open RankBand
theorem front (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (h : Walk T.row M q) (hw : Widths M x y) (hij : i ≠ j)
    (hq : q = orient σ (A++[i]) (B++i::W)) (hy : d + spanLen W y ≤ y i) :
    min (height q (undo M z) i) (wing (Mirror.side σ) q (undo M z) j) *
      min (y j) d ≤ wallRate T*u := by
  have hz := source_base T.cut T.standard he.tall
  have hz' : product ℝ M *ᵥ undo M z ∈ cone T.row := by rw [cancel h]; exact hz.1
  have ht : ∀ i, height T.row (product ℝ M *ᵥ undo M z) i ≤ 1 := by
    rw [cancel h]
    exact fun m ↦ (height_le hz.1 m).trans_eq hz.2
  subst d
  have hc := (Coil.funded hk T.standard hr T.standard hw.positive he.ind he.pos
    (abs_pos.mp hd) f).1
  have hm := (le_add_of_nonneg_left hd.le).trans (rate_bound he hu hf rfl)
  have hp := h.valid T.standard.1
  have hv := spanLen_nonneg W (h.width_iff.mp hw).1
  cases σ
  · have h₁ : End q i B W := ⟨hp,⟨A,by rw [hq]; rfl⟩,by rw [hq]; rfl⟩
    exact (Circuit.top h T.standard.1 hw hz' ht hc hij (by rw [h₁.jump]; exact neg_nonpos.mpr hv)
      (by rw [h₁.jump,sub_neg_eq_add]; exact hy)).trans hm
  have h₁ : End (Shape.turn q) i B W :=
    ⟨Shape.valid_turn hp,⟨A,by rw [hq]; rfl⟩,by rw [hq]; rfl⟩
  have h₂ : q.jump y i = spanLen W y := by
    have h₃ := h₁.jump y
    simp only [Rows.jump,Shape.turn] at h₃ ⊢
    linarith only [h₃]
  exact (Circuit.bottom h T.standard.1 hw hz' ht hc hij (by rwa [h₂])
    (by rwa [h₂])).trans hm

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
