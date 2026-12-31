module

public import PCoeff.SwellTall

/-! # Bounding the coefficients of an improved comparison -/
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
namespace Swell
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


variable {m₁ n₁ : ℕ}

theorem second (hd : 0 < d) (hc : 0 < c) (hL : 0 < L)
    (hl : c/2*d < L*g) (hm : ((N₀:ℝ)+1)*L ≤ Q*(c/2))
    (hn : (n₁:ℝ)*g ≤ (N₀+1)*d) : (n₁:ℝ) ≤ Q := by
  apply le_of_mul_le_mul_right _ (mul_pos (half_pos hc) hd)
  calc
    _ ≤ n₁*(L*g) := mul_le_mul_of_nonneg_left hl.le (by positivity)
    _ = (n₁*g)*L := by ring
    _ ≤ ((N₀+1)*d)*L := mul_le_mul_of_nonneg_right hn hL.le
    _ = ((N₀+1)*L)*d := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hm hd.le).trans_eq (by ring)

theorem height_bounds (hm : 0 < m₁) (hm' : (m₁:ℝ) ≤ Q) (hn : (n₁:ℝ) ≤ Q)
    (hδ : 0 < δ) (hl : δ ≤ s*d) (hu : s*d ≤ L) (hd : 0 < d) (hh : 0 < h₁)
    (hi : R*(h₁*d) < 1) (hR : 1 ≤ R) (hb : Q ≤ R*δ)
    (he : t = m₁*s+n₁*h₁ ∨ t = m₁*s-n₁*h₁) :
    0 < t ∧ t*d ≤ Q*(L+1) := by
  have he₀ := mul_pos hh hd
  have he₁ := hδ.trans_le hl
  have he₂ : 1 ≤ (m₁:ℝ) := by exact_mod_cast hm
  have ha := le_mul_of_one_le_left he₁.le he₂
  have hq := he₂.trans hm'
  have hv : n₁*(h₁*d) < δ := calc
    _ ≤ (R*δ)*(h₁*d) := mul_le_mul_of_nonneg_right (hn.trans hb) he₀.le
    _ = R*(h₁*d)*δ := by ring
    _ < δ := mul_lt_of_lt_one_left hδ hi
  have hr := le_mul_of_one_le_left he₀.le hR
  have hy := mul_le_mul hn (hr.trans hi.le) he₀.le (zero_le_one.trans hq)
  have hx := mul_le_mul hm' hu he₁.le (zero_le_one.trans hq)
  have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n₁) he₀.le
  have H : 0 < t*d ∧ t*d ≤ Q*(L+1) := by
    rcases he with rfl|rfl <;> constructor <;> linarith only [ha,hl,hδ,hx,hy,hz,hv]
  exact ⟨pos_of_mul_pos_left H.1 hd.le,H.2⟩

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
