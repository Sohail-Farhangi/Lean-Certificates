module

public import PCoeff.QuayExact

/-! # Either pair of opposite row flags is small -/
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


def Opposed (p : Rows (Fin k)) (z : Space k) (i j : Fin k) (d b : ℝ) :=
  (|position p.top z j| * d ≤ b ∧ |position p.bottom z i| * d ≤ b) ∨
  (|position p.top z i| * d ≤ b ∧ |position p.bottom z j| * d ≤ b)

theorem opposing (hc : z ∈ cone p) (hd : 0 < d) (hh : PairCost p z i j d b)
    (hi : 2*b < height p z i*d) (hj : 2*b < height p z j*d) :
    Opposed p z i j d b := by
  have hd' (n) : |position p.bottom z n| = dn p z n := by
    rw [← abs_neg,show -position p.bottom z n = dn p z n from rfl,abs_of_nonneg (hc.2 n)]
  have hu (n) : |position p.top z n| = Suspend.up p z n := abs_of_nonneg (hc.1 n)
  rw [height_eq,add_mul] at hi hj
  rw [PairCost,min_mul_of_nonneg _ _ hd.le,min_mul_of_nonneg _ _ hd.le,min_le_iff,
    min_le_iff] at hh
  rw [Opposed,hu,hu,hd',hd']
  rcases hh with ⟨h₁|h₁,h₂|h₂⟩
  · linarith only [hi,h₁,h₂]
  · exact .inr ⟨h₁,h₂⟩
  · exact .inl ⟨h₁,h₂⟩
  linarith only [hj,h₁,h₂]

theorem opposed_swap (hh : Opposed p z i j d b) : Opposed (Shape.turn p) (-z) j i d b := by
  simp only [Opposed,Shape.turn,Mirror.neg_pos,abs_neg] at *
  tauto

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
