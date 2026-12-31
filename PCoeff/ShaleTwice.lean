module

public import PCoeff.ShalePack

/-! # Two sufficiently broad and high opposing terminals violate coldness -/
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


theorem twice (hq : q = orient σ (A++[i]) (B++i::(C++[j])))
    (hne : i ≠ j) (hi : 1 ≤ R * (height q v i * d)) (hj : 1 ≤ R * (height q v j * d))
    (hw : d ≤ y i) (hw' : d ≤ y j) :
    ∃ m n, Hot q y v m n d R := by
  subst q
  cases σ
  · exact ⟨i,j,⟨A,rfl⟩,⟨B ++ i::C,by simp [orient]⟩,hne,hw,hw',.inl ⟨hi,.inr hj⟩⟩
  exact ⟨j,i,⟨B ++ i::C,by simp [orient]⟩,⟨A,rfl⟩,hne.symm,hw',hw,.inl ⟨hj,.inr hi⟩⟩

theorem distinct (hp : q.Valid) (hq : q = orient σ (A++[i]) (B++i::((C++[j])++W))) :
    i ≠ j ∧ j ∉ W := by
  have hn := (hp.losing σ).1
  rw [hq,losing_orient] at hn
  have hW := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  exact ⟨by rintro rfl; exact hW.1 (by simp),hW.2.disjoint (by simp)⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
