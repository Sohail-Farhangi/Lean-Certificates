module

public import PCoeff.CapeWin

/-! # A narrow exit label outside the compact exceptional cloud -/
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
namespace Gulf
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

open Cape PMix.SectionMap Radial.Upper


open Riding.Ports

def cloudCost (k : ℕ) (D : ℝ) := 4*(k:ℝ)+1+D*slack k

theorem narrow (hk : 4 ≤ k) (hp : Solitary p) (ho : (interior (cone p)).Nonempty)
    (h : End p i B C) (hn : C ≠ []) (hx : ∀ j, 0 < x j) (hz : z ∈ cone p)
    (ha : (x,z) ∈ Axis.key p i C u) (hD : 0 ≤ D)
    (hc : (x,z) ∉ Cavity.compacted p i ((1+2*cloudCost k D)*u)) :
    ∃ j, D * x j < spanLen C x := by
  obtain ⟨ht,hd,hw,_,hl⟩ := ha
  have H : Deal p x z i B C (u*(height p z ⬝ᵥ x)) :=
    ⟨h,hx,hz,by linarith only [hd,hw],hl⟩
  have h₀ := H.positive
  have hs := slack_pos k
  have h₁ : cloudCost k D * (u*(height p z ⬝ᵥ x)) < height p z i * spanLen C x := by
    by_contra! he
    exact hc (H.small_envelope hp hn ht rfl (by unfold cloudCost; positivity) he)
  unfold cloudCost at h₁
  have h₂ : 4*k*(u*(height p z ⬝ᵥ x)) < spanLen C x * PMix.Zip.L p z i := by
    rw [height_roof,PMix.Zip.roof] at h₁
    linarith only [h₁,H.winner,mul_nonneg (mul_nonneg hD hs.le) h₀]
  obtain ⟨j,hj,hj',h₃,h₄⟩ := H.select hp h₂
  have H' : Riding.Ports.Principal p x z i j B C (u*(height p z ⬝ᵥ x)) :=
    ⟨H,hp,ht,hj,hj',h₃,h₄⟩
  obtain ⟨P,_,_,hm,_,_⟩ := H'.pick (by omega) ho
  refine ⟨P.pivot,lt_of_mul_lt_mul_left ?_ (height_nn hz i)⟩
  linarith only [h₁,mul_le_mul_of_nonneg_left (hm _ P.mem).2 hD,h₀,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h₀]

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
