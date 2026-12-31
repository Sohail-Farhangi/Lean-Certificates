module

public import PCoeff.ShaleUseful

/-! # The hot test with the winning row unspecified -/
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


theorem heated (hq : q = orient σ (A++[i]) (B++i::(C++[j])))
    (hne : i ≠ j) (hd : 0 ≤ d) (hi : 1 ≤ R * (height q v i * d))
    (hj : d ≤ y j) (hw : d + y j ≤ y i) :
    ∃ m n, Hot q y v m n d R := by
  have hy := (le_add_of_nonneg_right (hd.trans hj)).trans hw
  subst q
  cases σ
  · exact ⟨i,j,⟨A,rfl⟩,⟨B ++ i::C,by simp [orient]⟩,hne,hy,hj,.inl ⟨hi,.inl hw⟩⟩
  exact ⟨j,i,⟨B ++ i::C,by simp [orient]⟩,⟨A,rfl⟩,hne.symm,hj,hy,.inr ⟨hi,hw⟩⟩

theorem terminal (hq : q = orient σ (A++[i]) B) :
    Terminal q.top i ∨ Terminal q.bottom i := by
  subst q
  cases σ
  · exact .inl ⟨A,rfl⟩
  exact .inr ⟨A,rfl⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
