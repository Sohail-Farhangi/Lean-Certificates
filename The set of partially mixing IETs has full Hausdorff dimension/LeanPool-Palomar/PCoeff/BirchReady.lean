module

public import PCoeff.BendCensus
public import PCoeff.AltoInitial
public import PCoeff.KeelDetect
public import PCoeff.TorchUnsigned

/-! # Sampling hypotheses for an unsigned selected column -/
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
namespace Birch
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto


theorem ready (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd : 0 < d) (hu : 0 ≤ u)
    (hc : Column T (widthMap H x) z d a u N₀ q M y i)
    (hm : 10*u ≤ y i*height q (undo M z) i) (hn : ¬ Signed q (undo M f)) :
    Riding.Alto.Ready q y (undo M z) (undo M f) (T.row.jump (widthMap H x) ⬝ᵥ f)
      u (height T.row z ⬝ᵥ widthMap H x) i := by
  have ht : Terminal q.top i ∨ Terminal q.bottom i := by
    obtain ⟨o,σ,A,B,heq⟩ := hc.edge
    rw [heq]
    cases σ
    · exact Or.inl ⟨A,rfl⟩
    · exact Or.inr ⟨A,rfl⟩
  have hz := source_base T.cut T.standard he.tall
  have ha := (T.toChanneled.bounds he.wide he.tall).2.2.2
  have hN : (N₀+1:ℝ) ≤ need N₀ := by
    unfold need; linarith only [Nat.cast_nonneg (α:=ℝ) N₀,sq_nonneg (N₀:ℝ)]
  have hN' := mul_le_mul_of_nonneg_right hN hd.le
  subst d
  have hl := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _) |>.trans
    (rate_bound he hu hf.2 rfl)) hc.room
  obtain ⟨hg,hh⟩ := Cliff.detect hc.path T.standard.1 hc.widths (slice_normal T.cut he.wide)
    (fun j ↦ (height_le hz.1 j).trans_eq hz.2) (he.ahead hc.path i).le hl ht hn
  refine ⟨hg,hh,widths_independent hc.path hc.widths he.ind,?_,hc.open_gap,?_,?_⟩
  · linarith only [hc.broad,hc.gap,hc.open_gap,hd,hN']
  · linarith only [hc.broad,hc.gap,hc.open_gap,hd,hN']
  linarith only [hm,mul_le_mul_of_nonneg_right ha hu]

end Birch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
