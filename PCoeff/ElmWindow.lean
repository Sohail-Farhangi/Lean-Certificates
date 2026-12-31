module

public import PCoeff.ElmDust

/-! # A bounded observation window for a concentrated pair -/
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


theorem Duo.window (D : Duo q y v i j d R) (hp : q.Valid)
    (hy : ∀ m, 0 < y m) (hv : ∀ m, 0 < height q v m)
    (hd : 0 < d) (ha : Outside y (height q v) i j a)
    (hu : height q v ⬝ᵥ y ≤ 1) (h₀ : 0 ≤ a) (h₁ : 1 ≤ L) (hb : y j ≤ L*d) :
    WindowCost q y v d (height q v j) L a := by
  have hi := (gap_le hp hy D.ends D.ne)
  have hj : y i ≤ y j := by linarith only [hi,D.fits,hd]
  have h₂ : height q v j * y j ≤ 1 :=
    (Finset.single_le_sum (f:=fun m ↦ height q v m*y m)
      (fun m _ ↦ mul_nonneg (hv m).le (hy m).le) (Finset.mem_univ j)).trans hu
  have h₃ : d ≤ y j := by linarith only [D.gap,D.fits,hd]
  have h₄ := le_mul_of_one_le_left h₀ h₁
  refine ⟨(hv j).le,(mul_le_mul_of_nonneg_left h₃ (hv _).le).trans (h₂.trans h₁),?_,?_⟩
  · intro m
    rcases eq_or_ne i m with rfl|hm
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr D.higher) (hy _).le).trans h₀
    rcases eq_or_ne j m with rfl|hm'
    · simpa using h₀
    rw [sub_mul]
    linarith only [ha m hm hm',mul_pos (hv j) (hy m)]
  intro m
  rcases eq_or_ne i m with rfl|hm
  · exact (mul_nonpos_of_nonneg_of_nonpos (hv _).le
      (sub_nonpos.mpr (hj.trans hb))).trans (h₀.trans h₄)
  rcases eq_or_ne j m with rfl|hm'
  · exact (mul_nonpos_of_nonneg_of_nonpos (hv _).le
      (sub_nonpos.mpr hb)).trans (h₀.trans h₄)
  rw [mul_sub]
  linarith only [ha m hm hm',h₄,mul_pos (hv m) ((hy _).trans_le hb)]

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
