module

public import PCoeff.ElmClear

/-! # A surviving bounded pair requires substantial area below the displacement -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


open Swell
variable {D : ℝ}

def Leak (T : Shining π) (Q D c u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    z ∈ inlet T.row T.L → ∀ {d}, Survey T H x z f d (Q*u)⁻¹ u →
    ∀ {q M y i j}, Walk T.row M q → Widths M X y → Duo q y (undo M z) i j d (Q*u)⁻¹ →
     y j ≤ c*d → ¬ Dust y (height q (undo M z)) d (D*u)

theorem leak (hg : Gauge T a K) (hu : 0 < u)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hQ : 0 < Q) (hQ' : Riding.Fennel.rate b < Q)
    (h₀ : 32 ≤ D) (h₁ : 16*Q ≤ D)
    (hL : 1 ≤ L) (h₂ : c ≤ L) (h₃ : 2*k*c ≤ (Speed.length T.L)⁻¹*L)
    (h₄ : 2*k*(wallRate T*(D*u)) ≤ (Speed.length T.L)⁻¹)
    (h₅ : wallRate T*u ≤ T.eps) (hc : Clear T a L (D*u) X z) :
    Leak T Q D c u X z := by
  rintro H x f rfl hz d hs q M y i j h hw hd hj ha
  have h₆ := rate_bound hs.entrance hs.rate hs.win.2 rfl
  have h₇ : d ≤ T.eps := by
    rw [hs.shift]
    exact ((le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans h₆).trans h₅
  have h₈ := mul_pos hQ hu
  have h₉ : (Q*u)⁻¹*(Riding.Fennel.rate b*u) < 1 := by
    rw [inv_mul_lt_iff₀ h₈,mul_one]
    exact mul_lt_mul_of_pos_right hQ' hu
  have hD : 1 ≤ D := by linarith only [h₀]
  have h₁₀ : D*u ≤ wallRate T*(D*u) := le_mul_of_one_le_left hc.unit.1.le
    (one_le_two.trans (wallRate_large T).le)
  have h₁₁ : 16 ≤ (Q*u)⁻¹*(wallRate T*(D*u)) := by
    rw [le_inv_mul_iff₀ h₈]
    linarith only [h₁₀,mul_le_mul_of_nonneg_right h₁ hu.le]
  have ho := hd.outside hs h₇ hg.symmetry hb h₉ h hw
    ((mul_le_mul_of_nonneg_right h₀ hu.le).trans h₁₀) h₁₁ (fun m hm ↦ (ha m hm).trans h₁₀)
  exact hd.cold hs h hw ho hc.unit.1.le h₄ hL h₂ hj h₃ (cold_of_clear hg hc hs hz hL hD)

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
