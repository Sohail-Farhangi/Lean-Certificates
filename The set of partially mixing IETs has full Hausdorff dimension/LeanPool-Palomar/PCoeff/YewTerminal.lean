module

public import PCoeff.YewWinner

/-! # Locating the substantial terminal rival with the origin retained -/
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
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm


namespace Tip
variable (P₀ : Tip T H x z f d R u wn q M y i)
include P₀

theorem terminal (ht : q = orient σ (A++[i]) (B++i::W)) (ha : 2*d ≤ spanLen W y) :
    ∃ C j, W = C++[j] ∧ i ≠ j ∧ d ≤ y j := by
  have hd := P₀.survey.pos
  have hl := P₀.wide
  have hi := P₀.active.1
  obtain ⟨C,j,V,rfl,hne,_,hj,hV,h₀⟩ := P₀.survey.find P₀.path P₀.widths hi
    (by linarith only [hd,hl]) (U:=[]) (C:=W) ht ha
  by_cases he : V = []
  · exact ⟨C,j,by simp [he],hne,hj⟩
  have hr : ¬ rival q i d y := by
    cases V using List.reverseRecOn with
    | nil => contradiction
    | append_singleton W m =>
      exact Boom.reserve (j:=m) ⟨σ,A,B++i::((C++[j])++W),by
        simpa [List.append_assoc] using ht⟩ (hV _ (by simp))
  obtain ⟨_,Y,h',hw',hY,hY'⟩ := steer P₀.valid P₀.pos ht (by linarith only [hl,h₀,hd])
  have hh : Ends (orient σ (A++[i]) (B++i::(V++(C++[j])))) i j :=
    ⟨σ,A,B++i::(V++C),by simp [List.append_assoc]⟩
  have hm := height_mono h' P₀.valid P₀.cone
  have hR := P₀.survey.large
  have hb := dwindles hw' hd.le hR hm
  exact (P₀.saved ⟨_,_,_,i,h',hw',by simp [arrows,he],
    reserved hb (away_of_free hr hi) hr ⟨j,i,hne.symm,hh.swap,by rwa [hY' _ hne.symm]⟩,
    by linarith only [hl,h₀,hd,hY],brighter hd.le hR (hm i) hi,Bend.self ..⟩).elim

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
