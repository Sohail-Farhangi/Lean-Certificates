module

public import PCoeff.ElmDust

/-! # Height of the new winner when the pair carries the area -/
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


theorem Duo.high (D : Duo q y v i j d R) (hp : q.Valid)
    (hy : ∀ m, 0 < y m) (hv : ∀ m, 0 < height q v m)
    (hd : 0 < d) (ha : Outside y (height q v) i j a)
    (hu : b ≤ height q v ⬝ᵥ y) (h₀ : 0 ≤ a)
    (h₁ : 2*k*a ≤ b) (h₂ : 0 < b) (hb : y j ≤ K*d)
    (h₃ : 2*k*K ≤ b*L) :
    1 ≤ L*(height q v j*d) := by
  have hi := (gap_le hp hy D.ends D.ne)
  have hj : y i ≤ y j := by linarith only [hi,D.fits,hd]
  have hh : height q v ⬝ᵥ y ≤ ∑ _ : Fin k, (a + height q v j*(K*d)) := by
    apply Finset.sum_le_sum
    intro m _
    rcases eq_or_ne i m with rfl|hm
    · exact (mul_le_mul D.higher (hj.trans hb) (hy _).le (hv _).le).trans
        (le_add_of_nonneg_left h₀)
    rcases eq_or_ne j m with rfl|hm'
    · exact (mul_le_mul_of_nonneg_left hb (hv _).le).trans (le_add_of_nonneg_left h₀)
    rw [mul_comm]
    exact (ha m hm hm').trans (le_add_of_nonneg_right
      (mul_pos (hv _) ((hy _).trans_le hb)).le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ h₂
  linarith only [hu,hh,h₁,mul_le_mul_of_nonneg_right h₃ (mul_pos (hv j) hd).le]

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
