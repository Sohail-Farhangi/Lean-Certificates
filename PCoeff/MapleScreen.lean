module

public import PCoeff.MapleCharge
public import PCoeff.MaplePreserve

/-! # Hypotheses on the flags and gains at all intermediate cuts -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

structure Screen (σ : Side) (D t A₀ : ℝ) (p : Rows (Fin k))
    (l : List (Arrow (Fin k))) (x z : Space k) : Prop where
  flag : ∀ ⦃q M y⦄, M <+: l → Walk p M q → Widths M x y →
    ∀ m, D < y m → wing (Mirror.side σ) q (undo M z) m ≤ t
  cost : ∀ ⦃q M y r e J Y⦄, M++(e::J) <+: l → Walk p M q → Widths M x y →
    Walk q (e::J) r → Widths (e::J) y Y → Wren.fixed e.side (e::J) → e.side = σ →
    ∀ m, D < Y m → height q (undo M z) m < height r (undo (M++(e::J)) z) m →
      height r (undo (M++(e::J)) z) m - height q (undo M z) m ≤
        2*height q (undo M z) e.winner + A₀*t

theorem slice_path (h : Walk p (M++l) q) (hw : Widths (M++l) x y) :
    ∃ r Y, Walk p M r ∧ Widths M x Y ∧ Walk r l q ∧ Widths l Y y := by
  induction M generalizing p x with
  | nil => exact ⟨p,x,.nil _,⟨hw.positive,rfl⟩,h,hw⟩
  | cons e M ih =>
    rw [List.cons_append] at h hw
    obtain ⟨u,hu,hv⟩ := hw
    cases h with
    | cons he hh =>
      obtain ⟨r,Y,h₁,h₂,h₃,h₄⟩ := ih hh hv
      exact ⟨r,Y,.cons he h₁,⟨u,hu,h₂⟩,h₃,h₄⟩

theorem Screen.prefix (S₀ : Screen σ D t A₀ p l x z) (hM : M <+: l) :
    Screen σ D t A₀ p M x z :=
  ⟨fun _ _ _ h ↦ S₀.flag (h.trans hM),fun _ _ _ _ _ _ _ h ↦ S₀.cost (h.trans hM)⟩

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
