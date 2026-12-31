module

public import PCoeff.ShaleObstruction
public import PCoeff.HelmRare
public import PCoeff.KeelActive

/-! # Travel and product estimates at a tall terminal with short opposing suffix -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


open Riding.Keel
def turns (R : ℝ) := ⌈R*R⌉₊
def costAt (R : ℝ) := Riding.Keel.price (turns R) (2*(1+turns R))
def floorAt (R : ℝ) := (2*(R*(R*R)))⁻¹

theorem costAt_pos (R : ℝ) : 0 < costAt R := by
  unfold costAt Riding.Keel.price
  positivity

theorem floorAt_pos (hR : 0 < R) : 0 < floorAt R := by
  unfold floorAt
  positivity

theorem times (hR : 0 < R) (hd : 0 < d) (hh : 1 ≤ R * (b*d))
    (ht : t*d ≤ R) (hg : g < 2*d) (hl : d ≤ R*R*g) :
    t ≤ turns R * b ∧ g + turns R * g ≤ ((2*(1+turns R) : ℕ):ℝ)*d ∧ floorAt R < g*b := by
  have hb : 0 < b :=
    pos_of_mul_pos_left (pos_of_mul_pos_right (zero_lt_one.trans_le hh) hR.le) hd.le
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hd
    calc
      _ ≤ R := ht
      _ ≤ R*R*(b*d) := by nlinarith only [mul_le_mul_of_nonneg_left hh hR.le]
      _ ≤ turns R*b*d := by
        rw [mul_assoc (turns R:ℝ)]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (mul_nonneg hb.le hd.le)

  · push_cast
    linarith only [hg,mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α:=ℝ) (turns R))]
  unfold floorAt
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left hl (mul_nonneg hR.le hb.le)]

theorem gap (hp : q.Valid) (hq : q = orient σ (A++[i]) (B++i::W))
    (hx : ∀ j, 0 < y j) : |q.jump y i| = spanLen W y := by
  have hu : 0 ≤ spanLen W y := spanLen_nonneg _ hx
  subst q
  cases σ
  · have he : End (orient Side.top (A++[i]) (B++i::W)) i B W := ⟨hp,⟨A,rfl⟩,rfl⟩
    rw [he.jump,abs_neg,abs_of_nonneg hu]
  have he : End (Shape.turn (orient Side.bottom (A++[i]) (B++i::W))) i B W :=
    ⟨Shape.valid_turn hp,⟨A,rfl⟩,rfl⟩
  have hj := he.jump y
  simp only [Rows.jump,Shape.turn] at hj ⊢
  rw [show position (orient Side.bottom (A++[i]) (B++i::W)).bottom y i -
    position (orient Side.bottom (A++[i]) (B++i::W)).top y i = spanLen W y by linarith only [hj],
    abs_of_nonneg hu]

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
