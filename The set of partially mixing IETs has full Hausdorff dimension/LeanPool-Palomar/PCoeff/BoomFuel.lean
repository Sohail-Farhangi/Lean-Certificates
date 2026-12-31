module

public import PCoeff.BoomBounded

/-! # A finite rank for broad labels including the current terminal status -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


def live (d : ℝ) (y : Space k) : Finset (Fin k) := Finset.univ.filter fun m ↦ d ≤ y m

def rival (q : Rows (Fin k)) (i : Fin k) (d : ℝ) (y : Space k) :=
  ∃ j w, j ≠ i ∧ Ends q j w ∧ d ≤ y j

def fuel (q : Rows (Fin k)) (i : Fin k) (d : ℝ) (y : Space k) : ℕ :=
  2*(live d y).card + if rival q i d y then 0 else 1

theorem fuel_bound (q : Rows (Fin k)) (i : Fin k) (d : ℝ) (y : Space k) :
    fuel q i d y ≤ 2*k+1 := by
  have hh : (live d y).card ≤ k := by simpa using (live d y).card_le_univ
  unfold fuel
  split <;> omega

theorem live_le (d : ℝ) (hw : Widths l y Y) : live d Y ⊆ live d y := by
  intro m hm
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at hm ⊢
  exact hm.trans (Edge.width_mono hw m)

theorem spent (hw : Widths l y Y) (ha : d ≤ y m) (hb : Y m < d) :
    fuel r j d Y < fuel q i d y := by
  have hh := Finset.card_lt_card (show live d Y ⊂ live d y from
    ⟨live_le d hw,fun hl ↦ hb.not_ge (Finset.mem_filter.mp
      (hl (Finset.mem_filter.mpr ⟨Finset.mem_univ m,ha⟩))).2⟩)
  unfold fuel
  split_ifs <;> omega

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
