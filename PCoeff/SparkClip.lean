module

public import PCoeff.SparkRounds

/-! # Uniform clipping on the sweep opposite a rotating terminal -/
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
namespace Spark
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


theorem clip (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (h : Walk T.row M q) (hw : Widths M x y)
    (hq : q = orient σ (A++[i]) (B++i::W))
    (hg : 0 < spanLen W y) (hb : 2*spanLen W y < y i) :
    y i * height q (undo M z) i * (sumClip W.toFinset y d - d) ≤
      wallRate T*u * (2*spanLen W y) := by
  have hp := h.valid T.standard.1
  have hh := he.ahead h i
  obtain ⟨n,hn,hl⟩ := rounds hh hg hb
  obtain ⟨hW,hi,J,hJ⟩ := laps hp hq n
  obtain ⟨hw',_,hY⟩ := sizes hJ hi (h.width_iff.mp hw).1 hl
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1
  rw [← div_le_iff₀ (show 0 < 2*spanLen W y by positivity),mul_div_right_comm]
  rw [hs] at hd ⊢
  rw [Deck.sub_width (S:=W.toFinset) (X:=undo J y)
    (fun m hm ↦ (hY m (List.mem_toFinset.mp hm)).symm)]
  refine Deck.cumulative (σ:=σ) hk hr he hu hf (h.append hJ.1) (widen h hw hJ.1 hw')
    rfl hd (by have := (h.width_iff.mp hw).1 i; positivity) ?_
  intro m hm
  rw [undo_append h hJ.1]
  exact hn.trans (Cape.growth hp hq hJ hi hW hv (List.mem_toFinset.mp hm))

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
