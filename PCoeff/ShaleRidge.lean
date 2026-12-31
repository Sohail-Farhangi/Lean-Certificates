module

public import PCoeff.ReefGoal
public import PCoeff.ShaleCritical
public import PCoeff.ShaleSigns

/-! # The one-step transition data at an arbitrary nontrivial threshold -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


structure RidgeAt (T : Shining π) (x z f : Space k) (q : Rows (Fin k))
    (D : Port T.row T.L T.R q) (y : Space k) (e : Arrow (Fin k)) (δ b : ℝ) : Prop where
  tile : x ∈ raw (marked T.L T.R D.gap.val)
  widths : Widths D.start x y
  critical : Shale.Crossing q y (height q (undo D.start z)) δ b e
  unsigned : ¬ Signed q (undo D.start f)
  delay : ∀ m, (height q (undo D.start z) m - height T.row z ⬝ᵥ f) * y m ≤
    missed T.row x f

theorem early (hx : Entrance T x z) (ht : 0 ≤ height T.row z ⬝ᵥ f) (h : Walk T.row M q)
    (hw : Widths M x y) (hn : ¬ Signed q (undo M f)) (m : Fin k) :
    (height q (undo M z) m - height T.row z ⬝ᵥ f) * y m ≤ missed T.row x f := by
  by_contra! h'
  have hz := source_base T.cut T.standard hx.tall
  have hz' (i) := (fee_pos T.cut).trans_le (source_floor T.cut T.standard hx.tall i)
  exact hn (Flint.signed h T.standard.1 hw (slice_normal T.cut hx.wide) hz'
    (fun i ↦ (height_le hz.1 i).trans_eq hz.2) ht h')

theorem start (hx : Entrance T x z) (hd : 0 ≤ δ)
    (hb : b + δ < (Speed.length T.L)⁻¹ * T.eps) :
    Opened δ b x (height T.row z) := by
  let i := T.label.a
  have hz := source_base T.cut T.standard hx.tall
  have ht := source_floor T.cut T.standard hx.tall i
  have hh := (T.toChanneled.zone.1 _ hx.wide).1 i
  have h₁ := mul_le_mul ht hh T.small.le ((fee_pos T.cut).le.trans ht)
  have h₂ := mul_le_mul_of_nonneg_right ((height_le hz.1 i).trans_eq hz.2) hd
  exact ⟨i,by linarith only [hb,h₁,h₂]⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
