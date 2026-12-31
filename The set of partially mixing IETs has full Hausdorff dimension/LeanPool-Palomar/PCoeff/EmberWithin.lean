module

public import PCoeff.EmberNear

/-! # A uniform alternative including shifts below the half gap -/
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
namespace Ember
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


theorem within (hsym : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z) (hx : x ∈ slice T.R)
    (hf : Wins H u x z f)
    (hc₀ : wallRate T*u₂ < minimum T)
    (hv : Above T.row (widthMap H x) z v (1-u₁))
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hg : g = |T.row.jump (widthMap H x) ⬝ᵥ v|)
    (hg' : 0 < g) (hu : d ≤ K*g) (hk : 0 ≤ K)
    (hm : d ≤ T.eps) (hm' : g ≤ T.eps)
    (ht : (K+1)*(height T.row z ⬝ᵥ v) < height T.row z ⬝ᵥ f)
    (hp : 0 < height T.row z ⬝ᵥ v) (ha : 0 ≤ u) (hb : 0 ≤ u₁)
    (hc : u+(K+1)*u₁ ≤ u₂) (hc' : u₂ < 1)
    (hh : Precision T (widthMap H x) z u₂ (g/2) (tariff' T*u₂*g)) :
    Near (T:=T) H x z u₂ (tariff' T*u₂*g) := by
  rcases le_total (g/2) d with hl|hl
  · exact near hsym hr he rfl hx hf.1 hc₀ hf.2 hv hs hg hg' hl hu hm hm' ht hp ha hb hc hc' hh
  have he' := (le_add_of_nonneg_right (show 0 ≤ (K+1)*u₁ by positivity)).trans hc
  have hv₀ := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have hu' : Above T.row (widthMap H x) z f (1-u₂) :=
    ⟨hf.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left he' 1) hv₀.le).trans hf.2.2⟩
  refine ⟨f,hu',hh f hu' (hs.symm.trans_le hl),escape hsym hr hx he (ha.trans he') hc₀ hu' ?_⟩
  intro j
  have h₁ := he.ahead (T.cut.loop H) j
  linarith only [hf.1 z he.tall j,h₁]

end Ember

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
