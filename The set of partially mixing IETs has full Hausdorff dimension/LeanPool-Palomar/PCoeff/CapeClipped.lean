module

public import PCoeff.CapeGrowth
public import PCoeff.CapeRounds

/-! # Repeated turns pay the clipped width at the reference height -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


open Gate.Deck
theorem clipped (hk : 4 ≤ k) (hr : Solitary T.row) (hc : Chill T x z f d R u)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u)) (hd : 0 < D)
    (h : Walk T.row M q) (hw : Widths M x y)
    (hq : q = orient σ (A++[i]) (B++i::W)) (hg : spanLen W y ≤ k*D)
    (ht : height q (undo M z) i ≤ t)
    (ha : Bank.cap k D t < (y i-D)*height q (undo M z) i) :
    t*(sumClip W.toFinset y d-d) ≤ wallRate T*u := by
  have he := hc.entrance
  have hp := h.valid T.standard.1
  have hh := he.ahead h i
  obtain ⟨n,hn,hl⟩ := rounds hd hh ht hg ha
  obtain ⟨hW,hi,J,hJ⟩ := laps hp hq n
  obtain ⟨hw',_,hY⟩ := sizes hJ hi (h.width_iff.mp hw).1
    (hl.trans_le (sub_le_self _ hd.le))
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1
  have hd' := hc.pos
  rw [hc.shift] at hd' ⊢
  rw [Deck.sub_width (S:=W.toFinset) (X:=undo J y)
    (fun m hm ↦ (hY m (List.mem_toFinset.mp hm)).symm)]
  refine Deck.cumulative (σ:=σ) hk hr he hu hf (h.append hJ.1) (widen h hw hJ.1 hw')
    rfl hd' (hh.le.trans ht) ?_
  intro m hm
  rw [undo_append h hJ.1]
  exact hn.trans (growth hp hq hJ hi hW hv (List.mem_toFinset.mp hm))

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
