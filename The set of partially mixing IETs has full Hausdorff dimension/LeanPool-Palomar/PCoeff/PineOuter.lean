module

public import PCoeff.PineRear

/-! # Exterior separation whenever there is room for a turn -/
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

theorem outer (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (h : Walk T.row M q) (hw : Widths M x y) (hij : i ≠ j)
    (hq : q = orient σ (A++[i]) (B++i::W)) (hy : d + spanLen W y ≤ y i)
    (hj : j ∉ W) :
    min (height q (undo M z) i) (height q (undo M z) j) * min (y j) d ≤
      2*(wallRate T*u) := by
  have h₁ := Torch.front hk hr he hu hf hs hd h hw hij hq hy
  have hp := h.valid T.standard.1
  have hx := (h.width_iff.mp hw).1
  obtain ⟨hn,hi,J,hJ⟩ := laps hp hq 1
  obtain ⟨hw',he',hY⟩ := Deck.sizes hJ hi hx (by
    simp only [Nat.cast_one,one_mul]; linarith only [hy,hd])
  have hm : undo J y j = y j := by rw [hJ.inv hi]; simp [Order.atom,hij.symm]
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1
  have hh := Cairn.untouched (z:=undo M z) hp hJ hj
  rw [Cliff.parts σ,Cliff.parts σ _ (undo M z),Cape.still hp hq hJ hi] at hh
  have hh' := add_right_cancel hh
  have h₂ := rear (σ:=σ) hk hr he hu hf hs hd (h.append hJ.1)
    (Cliff.widen h hw hJ.1 hw') hij (by
      rw [he',Nat.cast_one,one_mul]; linarith only [hy]) hi hj hn
    (fun m h₀ ↦ by
      rw [undo_append h hJ.1,Cairn.untouched hp hJ hi]
      simpa using Cape.growth hp hq hJ hi hn hv h₀)
    (Helm.gap hp hq (hJ.1.width_iff.mp hw').1)
  rw [undo_append h hJ.1,Cairn.untouched hp hJ hi,hh',hm] at h₂
  have h₃ : min (height q (undo M z) i) (height q (undo M z) j) ≤
      min (height q (undo M z) i) (wing σ q (undo M z) j) +
        min (height q (undo M z) i) (wing (Mirror.side σ) q (undo M z) j) := by
    rw [Cliff.parts σ _ _ j]
    have ha := wing_nn hv σ j
    have hc := wing_nn hv (Mirror.side σ) j
    have ht := height_nn hv i
    grind
  have h₄ := mul_le_mul_of_nonneg_right h₃ (le_min (hx j).le hd.le)
  linarith only [h₁,h₂,h₄]

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
