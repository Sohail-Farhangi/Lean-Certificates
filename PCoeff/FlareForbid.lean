module

public import PCoeff.FlareExit

/-! # Applying the obstruction on the remaining return path -/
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


theorem forbid (hk : 4 ≤ k) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hu : 0 ≤ u) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (h' : Walk q N T.row) (hs : spell H = M++N)
    (hc : Cushion q N y R K) (hK : 1 ≤ K)
    (hw' : ∀ j, R < y j) (hB : (2*K)^5*(amp T*b) ≤ R)
    (ha : k*(2*(wallRate T*u)*((2*K)^5*amp T)) < T.eps) :
    ¬ Near (T:=T) H x z u b := by
  rintro ⟨w,h₁,h₂,h₃⟩
  obtain ⟨i,_,_,_⟩ := T.standard.2
  obtain ⟨hd,hi⟩ := exit hx h₃ i
  have h₄ := unscaled T.cut hx H
  rw [hs] at h₄
  let d := |T.row.jump (widthMap H x) ⬝ᵥ w|
  have ht : Bound T.row (widthMap H x) z d (wallRate T*u) :=
    fun _ _ h₅ _ hw₅ ↦ row_costs hk hr he hu h₁ h₅ hw₅ rfl hd
  have h₅ := T.standard.1
  have h₆ := undo_cone h h₅ (source_base T.cut T.standard he.tall).1
  have h₇ := ample' T
  have h₈ := zero_le_one.trans h₇
  have h₉ := zero_le_one.trans hK
  refine obstruction (by omega) h' hc (h.valid h₅) h₆ (Cape.later h hw h' h₄) hK hd.le
    (le_mul_of_one_le_left hd.le h₇) ?_ hw' hi ?_ (ht.later h hw)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ h₈)
      (by positivity)).trans hB
  rw [conserved h h₅ hw]
  have h₀ := ha.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  linarith only [mul_lt_mul_of_pos_right h₀ hd]

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
