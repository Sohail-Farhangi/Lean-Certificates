module

public import PCoeff.ShaleHeated

/-! # The last broad interval in a losing row -/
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


theorem last_broad (hl : ∃ m ∈ U, d ≤ y m) :
    ∃ C j W, U = (C++[j])++W ∧ d ≤ y j ∧ ∀ m ∈ W, y m < d := by
  induction U with
  | nil => simp at hl
  | cons i U ih =>
    by_cases hu : ∃ m ∈ U, d ≤ y m
    · obtain ⟨C,j,W,hu',hj,hW⟩ := ih hu
      exact ⟨i::C,j,W,by rw [hu']; rfl,hj,hW⟩
    push Not at hu
    obtain ⟨m,hm,h₀⟩ := hl
    rcases List.mem_cons.mp hm with rfl|hm'
    · exact ⟨[],m,U,rfl,h₀,hu⟩
    exact ((hu m hm').not_ge h₀).elim

theorem omitted (hp : q.Valid) (hq : q = orient σ (A++[i]) (B++i::U)) :
    i ∉ U := by
  have hn := (hp.losing σ).1
  rw [hq,losing_orient] at hn
  exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1

theorem tail_width (hy : ∀ m, 0 < y m) :
    spanLen W y + y j ≤ spanLen ((C++[j])++W) y := by
  have h := spanLen_nonneg C hy
  simp only [spanLen,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at *
  linarith only [h]

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
