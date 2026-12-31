module

public import PCoeff.RaySparks
public import PCoeff.RayCollar
public import PCoeff.HingeAll

/-! # The entire fan contribution to the test, counted without multiplicity -/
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
open Mosaic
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

open Anchor
variable {E J : List (Arrow (Fin k))} {ρ : ℝ}


def captured (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u : ℝ) :=
  observed (test p E J) u ∩ flashes p E J u

def other (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u : ℝ) :=
  observed (test p E J) u \ flashes p E J u

def massRatio (p : Rows (Fin k)) (E J : List (Arrow (Fin k)))
    (G : ℝ → Set (Joint k)) (u : ℝ) := (pairedLaw p E J).real (G u) / scale k u

theorem captured_limit (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hr : Solitary p) (hb : 0 < b) (he : ∀ x ∈ slice J, ∀ o, b ≤ x o) :
    Tendsto (massRatio p E J (captured p E J))
      (𝓝[>] 0) (𝓝 (coefficient p E J)) := by
  have := law_one K hs
  obtain ⟨ρ,hρ,hM⟩ := exp_moment K hs
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := collar_choice K hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (sparks_limit K hs hc hk hρ hM hδ h₃)
    (chargeSum_limit hs hk E J) ?_ ?_
  · filter_upwards [unit_small] with u hu
    exact div_le_div_of_nonneg_right
      (measureReal_mono (sparks_subset K hs hr he hδ h₁ h₂ _ u)) (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  exact (div_le_div_of_nonneg_right (measureReal_mono inter_subset_right)
    (scale_pos k hu).le).trans (flashes_bound K hs hc hk hu)

end Strand

end Hinge

end Prism
end PMix.Fixed
