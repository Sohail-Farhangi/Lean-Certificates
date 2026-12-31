module

public import PCoeff.MapleScreen

/-! # Trim the last uninterrupted run of a prescribed label -/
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
namespace Hazel
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Traverse.Bank.Trove

def Clean (M : List (Arrow (Fin k))) (i : Fin k) :=
  ∀ J e, M = J++[e] → e.winner ≠ i

theorem Clean.stop (hc : Clean (M++l) i) (hn : l ≠ [])
    (hi : ∀ e ∈ l, e.winner = i) : False := by
  cases l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l e =>
    exact hc (M++l) e (List.append_assoc ..).symm (hi _ (by simp))

theorem trim (M : List (Arrow (Fin k))) (i : Fin k) :
    ∃ J l, M = J++l ∧ Clean J i ∧ ∀ e ∈ l, e.winner = i := by
  induction M using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl,by simp [Clean],by simp⟩
  | append_singleton M e ih =>
    by_cases he : e.winner = i
    · obtain ⟨J,l,rfl,hj,hl⟩ := ih
      exact ⟨J,l++[e],List.append_assoc ..,hj,fun a ha ↦ by
        rcases List.mem_append.mp ha with hm|hm
        · exact hl a hm
        rwa [List.mem_singleton.mp hm]⟩
    refine ⟨M++[e],[],by simp,?_,by simp⟩
    intro J a h
    rwa [← last_eq h]

end Hazel

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
