module

public import PCoeff.ShaleRidge

/-! # All larger admissible thresholds admit unsigned critical cuts -/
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

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem obtain_cut (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (ht : 0 ≤ height T.row z ⬝ᵥ f) (hp : Pin H x z f a)
    (hd : 0 ≤ δ) (hd' : 2*(|T.row.jump (widthMap H x) ⬝ᵥ f|/a) ≤ δ)
    (hb : 2*missed T.row (widthMap H x) f ≤ b)
    (hf : b + δ < (Speed.length T.L)⁻¹ * T.eps) :
    ∃ q, ∃ (D : Port T.row T.L T.R q), ∃ y e, RidgeAt T (widthMap H x) z f q D y e δ b := by
  obtain ⟨q,M,N,y,hL,_,h,h',hw,_,_,h₁,_,hn⟩ := hp
  have hz (i) := (fee_pos T.cut).trans_le (source_floor T.cut T.standard he.tall i)
  have hc : ¬ Opened δ b y (height T.row z ᵥ* product ℝ M) := by
    rw [← undo_height h T.standard.1]
    rintro ⟨i,hi⟩
    exact hi.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left hd' _) (he.ahead h i).le).trans
      ((h₁ i).trans hb))
  obtain ⟨r,L,J,Y,e,heq,h₂,h₃,hw₂,hw₃,hc'⟩ := Shale.critical h hw hz hd
    ((mul_nonneg zero_le_two measureReal_nonneg).trans hb) (start he hd hf) hc
  subst M
  have hn' := Shale.earlier h₂ h₃ T.standard.1 hn
  let D : Port T.row T.L T.R r :=
    ⟨L,(e::J)++N,H 0,h₂,h₃.append h',by rw [← List.append_assoc,hL,spell_one],by simp⟩
  have hD : D.block = H := by
    funext l; rw [Subsingleton.elim l 0]; rfl
  refine ⟨r,D,Y,e,(D.tile_eq he.wide).mpr ?_,hw₂,?_,hn',early he ht h₂ hw₂ hn'⟩
  · rw [hD]; exact (width_apply T.cut H hx).2
  rw [undo_height D.left T.standard.1]
  exact hc'

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
