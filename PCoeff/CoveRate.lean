module

public import PCoeff.CoveInside
public import PCoeff.CoveEdges

/-! # Uniform total budget at the observed horizontal displacement -/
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


def wallRate (T : Shining π) :=
  3 + Speed.length T.L + Speed.length T.L * (1 + Speed.length T.L)

theorem wallRate_large (T : Shining π) : 2 < wallRate T := by
  have : NeZero k := T.cut.ne
  have hh := Speed.length_pos T.L
  unfold wallRate
  nlinarith

theorem rate_bound (hx : Entrance T x z) (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : s = T.row.jump x ⬝ᵥ f) :
    |s| + volumeLoss T.row x f s ≤ wallRate T * u := by
  subst s
  have hh := Return.drift T.cut T.standard T.bent T.swept hu hx.wide hx.tall hf
  have hm := missed_upper T.cut T.standard T.bent T.swept hx.wide hx.tall hu hf
  rw [missed_eq T.standard.1 (slice_normal T.cut hx.wide).1 rfl] at hm
  unfold wallRate volumeLoss
  linarith

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
