module

public import PCoeff.PierBroad

/-! # Finding a terminal tower of appreciable area without using a period lock -/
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


open Traverse.Bank

def Calm (T : Shining π) (x z : Space k) (D t : ℝ) :=
  ∀ ⦃q M y⦄, Walk T.row M q → Widths M x y → Bank.Safe D t y (height q (undo M z))

theorem find_high (he : Entrance T x z) (hs : Solitary T.row) (hc : Calm T x z D t)
    (hd : 0 < D) (ht : 0 < t) (h : Walk T.row M q) (hw : Widths M x y)
    (hl : Bank.cap k D t < purse D t x (height T.row z) -
      purse D t y (height q (undo M z))) :
    ∃ r l Y i j, Walk T.row l r ∧ Widths l x Y ∧ Ends r i j ∧
      Bank.high D t r Y (height r (undo l z)) i := by
  by_contra! hn
  have hv : Tracking D t T.row x z (0:Space k) := by
    have hx := (slice_normal T.cut he.wide).1
    have h₀ : Widths [] x x := ⟨hx,rfl⟩
    have hg := hc (.nil _) h₀
    have hh := hn T.row [] x
    rw [show undo [] z = z by simp [undo,product]] at hg hh
    exact ⟨⟨T.standard.1,hx,he.pos,hg,fun {_ _} h₁ h₂ ↦
      (hh _ _ (.nil _) h₀ h₂ h₁).elim⟩,
      fun {_ _ _} h' hw' ↦ ⟨h'.valid T.standard.1,(h'.width_iff.mp hw').1,
        he.ahead h',hc h' hw',fun {_ _} h₁ h₂ ↦ (hn _ _ _ _ _ h' hw' h₂ h₁).elim⟩⟩
  have ho : Covers D t 0 T.row M x z :=
    fun _ _ _ _ _ _ h' hw' hh hh' ↦ (hn _ _ _ _ _ h' hw' hh hh').elim
  have hb := (Bank.balance h hw hs hv hd ht le_rfl ho).1
  rw [sub_zero] at hb
  exact hl.not_ge hb

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
