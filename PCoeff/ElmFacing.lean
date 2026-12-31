module

public import PCoeff.ElmRest

/-! # The terminal opponent lies in the suffix defining the jump -/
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

theorem facing (hp : q.Valid) (he : Ends q i j) (hn : i ≠ j) :
    ∃ σ A B W, q = orient σ (A++[i]) (B++i::W) ∧ j ∈ W := by
  obtain ⟨σ,A,B,h⟩ := he
  have hi := (hp.losing σ).2 i
  rw [h,losing_orient] at hi
  have hb := (List.mem_append.mp hi).resolve_right (by simp [hn])
  obtain ⟨C,V,rfl,_⟩ := List.eq_append_cons_of_mem hb
  exact ⟨σ,A,C,V++[j],by simpa only [List.append_assoc,List.cons_append] using h,by simp⟩

theorem gap_le (hp : q.Valid) (hy : ∀ m, 0 < y m) (he : Ends q i j) (hn : i ≠ j) :
    y j ≤ |q.jump y i| := by
  obtain ⟨σ,A,B,W,ht,hj⟩ := facing hp he hn
  have hh := ((hp.losing σ).1)
  rw [ht,losing_orient] at hh
  have hW := (List.nodup_cons.mp (List.nodup_append.mp hh).2.1).2
  rw [Helm.gap hp ht hy,spanLen,← List.sum_toFinset _ hW]
  exact Finset.single_le_sum (f:=y) (fun m _ ↦ (hy m).le) (List.mem_toFinset.mpr hj)

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
