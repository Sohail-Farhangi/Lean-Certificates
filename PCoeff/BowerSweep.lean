module

public import PCoeff.BowerAccount

/-! # Converting a sweep into a qualifying terminal column -/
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
namespace Bower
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


structure Bounds (T : Shining π) (d u a D t b : ℝ) (N : ℕ) : Prop where
  pos : 0 < d
  width : d ≤ D
  jump : k*D ≤ N*d
  time : 1 ≤ t
  reach : 16*need N*d*t ≤ b
  cost : N*d*t < a
  fee : wallRate T*u ≤ b

def Sweep (T : Shining π) (X z : Space k) (d a u : ℝ) (N : ℕ)
    (L₀ : List (Arrow (Fin k))) (D t b : ℝ) (i : Fin k) :=
  ∃ q M y, M <+: L₀ ∧ Column T X z d a u N q M y i ∧
    D < y i ∧ |q.jump y i| = Bank.tails D q y ∧
    height q (undo M z) i ≤ t ∧ b < (y i-D)*height q (undo M z) i

theorem Bounds.materialize (hb : Bounds T d u a D t b N₀)
    (he : Entrance T x z) (hc : b ≤ c)
    (hi : RegionAt T.row l x z D t i c) :
    Sweep T x z d a u N₀ l D t c i := by
  obtain ⟨q,M,y,j,hl,h,hw,hj,hD,hg,hg',ht,ha⟩ := hi
  have hh := he.ahead h i
  have hy := (h.width_iff.mp hw).1
  have hd := hb.pos.trans_le hb.width
  have hp := h.valid T.standard.1
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends hp hj
  have hv := hg'.trans hb.jump
  have hm : b < y i*height q (undo M z) i :=
    (hc.trans_lt ha).trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ hd.le) hh.le)
  refine ⟨q,M,y,hl,⟨h,hw,⟨j,hj⟩,?_,hv,?_,?_,?_⟩,hD,hg,ht,ha⟩
  · rw [Helm.gap hp hq hy]
    exact Order.span_pos hy (Cape.nonempty hp hq hh)
  · apply le_of_mul_le_mul_right _ hh
    refine le_trans ?_ (le_trans hb.reach hm.le)
    exact mul_le_mul_of_nonneg_left ht
      (mul_nonneg (mul_nonneg (by norm_num) (Cape.need_pos _).le) hb.pos.le)
  · exact (mul_le_mul hv ht hh.le ((abs_nonneg _).trans hv)).trans_lt hb.cost
  rw [mul_comm (height q (undo M z) i)]
  exact ((hb.fee.trans hc).trans_lt ha).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hb.width _) hh.le)

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
