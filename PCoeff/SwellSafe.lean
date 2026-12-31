module

public import PCoeff.SwellGauge

/-! # Uniform depth and separation for all encounters at a fixed multiplier -/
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


structure Safe (T : Shining π) (a D u : ℝ) (y z : Space k) : Prop where
  low : Below T a u
  unit : u ∈ Ioo (0:ℝ) 1
  deep : ∀ {H : Block T.row T.L T.R 1} {x g}, widthMap H x = y →
    x ∈ slice T.R → z ∈ source T.row T.L → Encounter T H x z g u → D*T.eps < den H x * g
  alone : ∀ {H : Block T.row T.L T.R 1} {x g b}, widthMap H x = y →
    Encounter T H x z g u → Encounter T H x z b u → g = b

theorem Gauge.safe (h : Gauge T a K) (hc : 0 < C₁) (hD : 0 ≤ D) :
    ∀ᶠ r in usual T, Safe T a D (C₁*r.1) r.2.1 r.2.2 := by
  obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
  obtain ⟨δ,hδ,_,_,h₁⟩ := cutoff T.cut T.small
  have hk : 3 ≤ k := le_trans (by decide) h.size
  have hs := strays_limit T.cut T.standard T.clean hk h.solitary hρ hM hδ h₁
  have hs' : Small T (strays T.row T.L T.R δ (Site.factor k ρ)) := hs
  have hK : 0 < 1+2*cloudCost k D := by
    unfold cloudCost; have := Riding.Ports.slack_pos k; positivity
  have hh : Small T (fun u ↦ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k D)*u)) :=
    Cavity.vanished T.cut T.standard T.clean hK
  filter_upwards [h.check hc,exclude hs' hc,exclude hh hc] with r ht hs₀ h₀
  refine ⟨ht.1,ht.2,?_,?_⟩
  · intro H x g hy hx hz he
    apply he.deep h.size h.symmetry h.solitary hx hz hD
    rw [hy]
    exact h₀
  intro H x g b hy he he'
  exact Encounter.unique hk ht.2 (δ:=δ) (Q:=Site.factor k ρ) (by rw [hy]; exact hs₀) he he'

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
