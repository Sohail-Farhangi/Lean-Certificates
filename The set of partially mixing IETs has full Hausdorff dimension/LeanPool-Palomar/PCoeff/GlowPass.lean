module

public import PCoeff.GlowCross
public import PCoeff.HelmAdvance

/-! # Each winner passes its height to the loser -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


variable {r : Rows (Fin k)}

theorem winner (hw : Widths l x X) (hi : X i < x i) :
    ∃ e ∈ l, e.winner = i := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := hw
    exact (lt_irrefl _ hi).elim
  | cons e l ih =>
    obtain ⟨y,hs,hw⟩ := hw
    by_cases he : i = e.winner
    · exact ⟨e,List.mem_cons_self,he.symm⟩
    obtain ⟨a,ha,heq⟩ := ih hw (hi.trans_eq (hs.2.2.2 _ he).symm)
    exact ⟨a,List.mem_cons_of_mem _ ha,heq⟩

theorem pass (h : Walk p l q) (hp : p.Valid) (hz : z ∈ cone p) (ha : e ∈ l) :
    height p z e.winner ≤ height q (undo l z) e.loser := by
  induction h generalizing z with
  | nil => simp at ha
  | @cons p r q a l hs h ih =>
    have h₁ : Walk p [a] r := .cons hs (.nil _)
    rw [show a::l = [a]++l from rfl,undo_append h₁ h]
    have hr := hs.valid hp
    have hv := undo_cone h₁ hp hz
    rcases List.mem_cons.mp ha with rfl|ha
    · refine le_trans ?_ (height_mono h hr hv _)
      rw [Bay.Helm.rise hs hp]
      exact le_add_of_nonneg_left (height_nn hz _)
    exact (height_mono h₁ hp hz _).trans (ih hr hv ha)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
