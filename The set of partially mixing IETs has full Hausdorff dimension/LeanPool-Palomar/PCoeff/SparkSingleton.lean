module

public import PCoeff.SparkBackward

/-! # Laps with a singleton suffix and a funded reverse sweep -/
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


theorem singleton (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (h : Walk T.row M q) (hw : Widths M x y)
    (hq : q = orient σ ((U++j::V)++[i]) (B++i::[j]))
    (hl : spanLen V y + (y i - n₀*y j) < y j) (hm : m ∈ V)
    (hp : 0 ≤ b) (hs : b < y m) (hd : 0 < y i - n₀*y j)
    (hc : wallRate T*u ≤ n₀ * height q (undo M z) i * b) :
    Precision T x z u (y i - n₀*y j) b := by
  have hq' := h.valid T.standard.1
  obtain ⟨hn,hi,J,hJ⟩ := laps hq' hq n₀
  obtain ⟨hw',hi',hj⟩ := sizes hJ hi (h.width_iff.mp hw).1
    (by simpa [spanLen] using sub_pos.mp hd)
  have hi'' : undo J y i = y i - n₀*y j := by simpa [spanLen] using hi'
  have ho := (hq'.winning σ).1
  rw [hq,winning_orient] at ho
  have ht (n) (hh : n ∈ V) : n ≠ i := by
    rintro rfl
    exact ho.disjoint (List.mem_append_right _ (List.mem_cons_of_mem _ hh)) List.mem_cons_self
  have he' (n) (hh : n ∈ V) : undo J y n = y n := by
    rw [hJ.inv hi]
    simp [Order.atom,ht n hh]
  rw [← hi'']
  refine backward hk hr he hu (h.append hJ.1) (widen h hw hJ.1 hw') hq ?_ hm
    (ht m hm) hp (by rw [he' _ hm]; exact hs) ?_
  · rw [hj j List.mem_cons_self,spanLen_append,show spanLen V (undo J y) = spanLen V y
      from congrArg List.sum (List.map_congr_left he')]
    simpa [spanLen,hi''] using hl
  rw [undo_append h hJ.1,lap_rise hq' hJ hn List.mem_cons_self]
  exact hc.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (he.ahead h j).le) hp)

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
