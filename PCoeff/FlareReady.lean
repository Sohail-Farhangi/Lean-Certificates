module

public import PCoeff.FlareWitness
public import PCoeff.FlareProduct

/-! # Arbitrarily small products of the comparisons supplied by visits -/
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


def Ready (T : Shining π) (X z : Space k) (δ u : ℝ) :=
  ∀ {H : Block T.row T.L T.R 1} {x g}, widthMap H x = X →
    Entrance T X z → Encounter T H x z g u → Witness T X z g u δ

theorem ready (h : Gauge T a K) (hd : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ r in usual T, Ready T r.2.1 r.2.2 δ (D*r.1) := by
  obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
  have hk := h.size
  obtain ⟨b,hb,he,_,h₃⟩ := cutoff T.cut (lt_min T.small hδ)
  have hs : Small T (strays T.row T.L T.R b (Site.factor k ρ)) :=
    strays_limit T.cut T.standard T.clean (by omega) h.solitary hρ hM hb h₃
  filter_upwards [exclude hs hd]
  rintro ⟨u,X,z⟩ hs₀ H x g rfl hh hf
  obtain ⟨hg,hg',v,hv,hv',hp,ht⟩ :=
    witness hk h.symmetry h.solitary hh hf hs₀ hb (le_min_iff.mp he).1
  exact ⟨hg,hg',v,hv,hv',hp,ht.trans (le_min_iff.mp he).2⟩

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
