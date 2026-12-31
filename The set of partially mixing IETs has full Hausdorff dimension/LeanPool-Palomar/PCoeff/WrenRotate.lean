module

public import PCoeff.JuniperConfine

/-! # Reading a step in a fixed orientation -/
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
namespace Wren
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

theorem rotate (hs : Step p e q) (hσ : e.side = σ)
    (hp : p = orient σ (A++[i]) (B++i::W)) (_hb : i ∉ B) :
    e.winner = i ∧ ∃ U, W = U++[e.loser] ∧
      q = orient σ (A++[i]) (B++i::e.loser::U) := by
  obtain ⟨hne,C,F,G,hF,hG,h₁,h₂⟩ := hs
  rw [hσ] at h₁ h₂
  obtain ⟨hc,hb'⟩ := orient_inj (hp.symm.trans h₁)
  have he := last_eq hc
  subst i
  obtain ⟨rfl,_⟩ := List.append_inj' hc rfl
  obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hF
    (show e.winner ∉ G++[e.loser] by simp [hG,hne])).mp hb'.symm
  exact ⟨rfl,G,rfl,h₂⟩

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
