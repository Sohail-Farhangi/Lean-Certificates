module

public import PCoeff.SwellClear

/-! # Applying the common exclusions to any successful comparison -/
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
namespace Swell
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


theorem Clear.launch (hc : Clear T a R u (widthMap H x) z) (hg : Gauge T a K)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hR : 1 ≤ R) (ht : (height T.row z ⬝ᵥ f)*d ≤ R) :
    Launch T H x z f d R a K u := by
  subst d
  have h₀ := zero_le_one.trans hR
  have hu := hc.unit
  have hb := hc.wall
  have hh := (exit_bound (C:=T.toChanneled) hx he.tall hc.gentle hf rfl).1
  have ht' := hc.wall
  rw [← mul_assoc] at ht'
  have hcc : Cold T (widthMap H x) z f R u :=
    fun _ D hD _ hw _ hw' _ _ ho ↦ hc.outside
      (hot_capture hg.size hg.symmetry hg.solitary he hz hc.gentle ⟨hu.1,hu.2.le⟩ hf.2
        D hD hw rfl hh h₀ ht' hw' ho)
  have h₁ := chill hx he hf rfl hh hR hu.1.le hcc
  have hs := rate_bound he hu.1.le hf.2 rfl
  have h₂ := (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
    (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hs
  let A : Spot T.toChanneled := ⟨widthMap H x,z,he.wide,he.tall⟩
  exact ⟨hg.size,hg.symmetry,hg.solitary,hc.ready,hx,hf,h₁,
    by linarith only [hb],(mul_le_mul_of_nonneg_left h₂ h₀).trans hc.eps.le,
    (A.time_pos hc.gentle hf.2).1.le,ht,hu.1.le,hg.wide,hg.small⟩

def reserve (k : ℕ) (R : ℝ) := max R (k*fare R)

theorem Clear.cruise (hc : Clear T a (reserve k R) u (widthMap H x) z) (hg : Gauge T a K)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hR : 1 ≤ R) (ht : (height T.row z ⬝ᵥ f)*d ≤ R) :
    Cruise T H x z f d R (reserve k R) a K u := by
  have h₁ : R ≤ reserve k R := le_max_left _ _
  exact ⟨hc.launch hg hx hz he hf hs (hR.trans h₁) (ht.trans h₁),hR,ht,h₁,le_max_right _ _⟩

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
