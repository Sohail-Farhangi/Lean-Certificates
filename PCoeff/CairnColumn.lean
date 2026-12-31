module

public import PCoeff.SpraySettings
public import PCoeff.CapeSpray
public import PCoeff.SurfCompact

/-! # Encounter certificate from a rotating column with regular visits -/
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
namespace Cairn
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


structure Column (T : Shining π) (X z : Space k) (d a u : ℝ) (N : ℕ) (q : Rows (Fin k))
    (M : List (Arrow (Fin k))) (y : Space k) (i : Fin k) : Prop where
  path : Walk T.row M q
  widths : Widths M X y
  edge : ∃ j, Ends q i j
  open_gap : 0 < |q.jump y i|
  gap : |q.jump y i| ≤ N*d
  broad : 16*need N*d ≤ y i
  small : |q.jump y i| * height q (undo M z) i < a
  room : wallRate T*u < height q (undo M z) i * (y i-d)

def fee (R : ℝ) (J N : ℕ) := Riding.Spray.budget R J (N*N)

def Sparse (T : Shining π) (X z : Space k) (q : Rows (Fin k))
    (M : List (Arrow (Fin k))) (y : Space k) (i : Fin k) (J : ℕ) (b : ℝ) :=
  Riding.Spray.Thin q y (undo M z) i
    (Riding.Spray.radius J (y i) (height q (undo M z) i) (q.jump y i))
    ((height T.row z ⬝ᵥ X)*b)

theorem Column.win (hc : Column T (widthMap H x) z d a u N₀ q M y i)
    (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hu : 0 ≤ u) (hd : 0 < d) (hm : (N₀+1)*d ≤ T.eps)
    (hJ : 12 ≤ J₀) (hn : k*J₀ < N₀) (R : ℝ)
    (hT : Sparse T (widthMap H x) z q M y i J₀ (R*u)) :
    Wins H (fee R J₀ N₀*u) x z (pole M i) := by
  have h₀ := rate_bound he hu hf.2 rfl
  unfold volumeLoss at h₀
  rw [← missed_eq T.standard.1 (slice_normal T.cut he.wide).1 rfl] at h₀
  have hl := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _) |>.trans h₀) hc.room
  obtain ⟨j,hj⟩ := hc.edge
  obtain ⟨n,τ,h₁,h₂,h₃,h₄⟩ := settings hJ hn hd hc.open_gap (he.ahead hc.path i)
    hc.gap hc.broad
  exact spray_win hr he hf hc.path hc.widths hj hs
    (by linarith only [hm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N₀) hd.le])
    hl R _ hT h₄ h₁ (h₂.trans hm) h₃

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
