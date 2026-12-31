module

public import PCoeff.WillowCarry
public import PCoeff.WrenTotal
public import PCoeff.WrenWider

/-! # Splitting into maximal runs of the same winning side -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

def Next (e : Arrow (Fin k)) (J : List (Arrow (Fin k))) :=
  ∀ f L, J = f::L → f.side ≠ e.side

theorem chop (e : Arrow (Fin k)) (l : List (Arrow (Fin k))) :
    ∃ M J, l = M++J ∧ Wren.fixed e.side (e::M) ∧ Next e J := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp [Wren.fixed],by simp [Next]⟩
  | cons a l ih =>
    by_cases ha : a.side = e.side
    · obtain ⟨M,J,rfl,hh,hJ⟩ := ih
      refine ⟨a::M,J,rfl,?_,hJ⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl|rfl|hb
      · rfl
      · exact ha
      exact hh _ (List.mem_cons_of_mem _ hb)
    refine ⟨[],a::l,rfl,by simp [Wren.fixed],?_⟩
    rintro b L hh
    rwa [← (List.cons.inj hh).1]

theorem ready_after (h : Walk p (e::l) q) (hs : Wren.fixed e.side (e::l))
    (ht : Walk q J r) (hn : Next e J)
    (hd : D < y e.winner) (hw : e.side ≠ σ → z e.winner ≤ t) :
    ready σ D t y z J := by
  intro a L he
  have h₁ := hn a L he
  subst J
  cases ht with
  | cons hf _ =>
    rw [Wren.switch h hs hf h₁]
    exact ⟨hd,fun hh ↦ hw (by rw [hh] at h₁; exact h₁.symm)⟩

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
