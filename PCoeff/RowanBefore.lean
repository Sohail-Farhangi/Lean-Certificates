module

public import PCoeff.RowanRise

/-! # A qualifying descendant cannot cross the specified end -/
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
namespace Rowan
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


theorem Beyond.pass (he : Beyond r Y v o (l++N) i d R B₀)
    (hit : i ∈ itinerary l j) : Beyond r Y v o N j d R B₀ :=
  ⟨fun hm ↦ he.1 (Bend.spread hit hm),fun m hm ↦ he.2 m (Bend.spread hit hm)⟩

theorem before (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (h' : Walk q l r) (hw : Widths l y Y)
    (he : Beyond r Y (undo (M++l) z) o l i d R B₀)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (ha : Walk q N p₁) (hy : Widths N y v₁)
    (hit : i ∈ itinerary N j) (hj : B₀*d ≤ v₁ j) :
    N.length < l.length := by
  by_contra! hn
  obtain ⟨J,rfl,hJ⟩ := h'.rest ha hw hy hn
  have hY := Cape.later h' hw hJ hy
  rw [itinerary_append] at hit
  obtain ⟨m,hm,h₁⟩ := List.mem_flatMap.mp hit
  exact he.2 m h₁ (hj.trans (Bank.Trove.fits hJ hY hm))
    (propagate hc.entrance hc.pos hc.large h h' hi h₁)

theorem through (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (h' : Walk q l r) (hw : Widths l y Y)
    (he : Beyond r Y (undo (M++l) z) o l i d R B₀)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (ha : Walk q N p₁) (hy : Widths N y v₁)
    (hit : i ∈ itinerary N j) (hj : B₀*d ≤ v₁ j) :
    ∃ J, l = N++J ∧ Walk p₁ J r ∧ Widths J v₁ Y := by
  have hn := before hc h h' hw he hi ha hy hit hj
  obtain ⟨J,rfl,hJ⟩ := ha.rest h' hy hw hn.le
  exact ⟨J,rfl,hJ,Cape.later ha hy hJ hw⟩

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
