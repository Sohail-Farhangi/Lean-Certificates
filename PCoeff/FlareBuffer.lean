module

public import PCoeff.FlareCost

/-! # Clearance along the entire remaining path of a modest visit -/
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
namespace Flare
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


theorem buffered (h : Site T.row) (P : Port T.row T.L T.R h.chart.val)
    (hu : 1 ≤ Hinge.size u) (hk : k ≤ Hinge.size u)
    (ha : (x,z) ∈ h.modest P δ Q u)
    (hc : Roomy h.chart.val h.w N₀ u (undo P.start x)) :
    Cushion h.chart.val P.rest (undo P.start x)
      (Glow.width u*undo P.start x h.w) ((Hinge.size u^3)^k) := by
  have : NeZero k := T.cut.ne
  have ht : Speed.length (spell P.block) ≤ Hazard.rangeAt Q u := by
    have hh := ha.2.2
    rw [roof_poslen _ (by decide)] at hh
    exact (Real.log_le_iff_le_exp (Speed.length_pos _)).mp hh
  rw [P.form] at ht
  obtain ⟨v,hv⟩ := T.standard.interior_point
  exact cushion (P.left.valid T.standard.1) ⟨_,undo_inside P.left T.standard.1 hv⟩
    (h.signal (x:=undo P.start x) (z:=undo P.start z) ha.1.2)
    hc ((Anchor.suffix_le P.right _).trans ht) (sq_nonneg _) (one_le_pow₀ hu) (cubic hu hk)

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
