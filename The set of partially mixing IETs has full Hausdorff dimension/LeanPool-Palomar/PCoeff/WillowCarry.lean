module

public import PCoeff.WillowMetered

/-! # Maintaining the height invariant through a maximal run -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

theorem carry {P P' : Space k} (h : Metered σ D t A₀ x P v l)
    (ha : 0 ≤ A₀) (ht : 0 ≤ t) (hz : ∀ i, 0 < z i) (hw : y ≤ x) (hv : v ≤ z)
    (hb : ∀ i, D < x i → v i ≤ P i+t)
    (hr : Holds D t x y v z → ready σ D t x v l → ready σ D t y z J)
    (he : ∀ m, D < y m → P m < P' m → ∃ w, D < x w ∧ P' m - P m ≤ 2*v w+A₀*t)
    (hg : Holds D t x y v z → (ready σ D t y z J → ready σ D t x v l) →
      ∀ m, D < y m → P m < P' m → P' m - P m ≤ pool t z - pool t v) :
    Metered σ D t A₀ y P' z J := by
  intro m hm
  have hp := h m (hm.trans_le (hw m))
  rcases compare_stage hw hv hr with hs|⟨hs,hc,hr'⟩
  · have h₁ := spend ha ht (ceiling σ D t x v l) hs
    have h₂ := pool_cap t v
    have h₃ := pool_pos ht hz
    rcases le_or_gt (P' m) (P m) with hl|hl
    · have h₄ := mul_nonneg (zero_le_one.trans (scale_one k ha (stage σ D t x v l))) ht
      linarith only [hp,h₁,h₂,h₃,h₄,hl,ht,mul_nonneg ha ht,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht]
    obtain ⟨w,hw',h₄⟩ := he m hm hl
    linarith only [hp,h₁,h₂,h₃,h₄,h w hw',hb w hw']
  rw [hs]
  rcases le_or_gt (P' m) (P m) with hl|hl
  · linarith only [hl,hp,pool_mono t hv]
  linarith only [hp,hg hc hr' m hm hl]

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
