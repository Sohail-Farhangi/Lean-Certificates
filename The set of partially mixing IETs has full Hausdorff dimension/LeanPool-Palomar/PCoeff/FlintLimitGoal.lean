module

public import PCoeff.FlintUpper

/-! # Reduction to the scaled volume at the last wide cut -/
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

open Site

def NegligiblePins (T : Shining π) :=
  ∀ a : ℝ, 0 < a → Tendsto (massRatio T.row T.L T.R (residue T a))
    (𝓝[>] 0) (𝓝 0)

theorem pin_limit (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hf : Solitary T.row)
    (hl : ∀ g : Site T.row, g.FullSignal) (hv : NegligiblePins T) :
    Tendsto (hitRatio T) (𝓝[>] 0) (𝓝 (coefficient T.row T.L T.R)) := by
  obtain ⟨a,ha,hh⟩ := residue_upper hk ht hf
  obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := cutoff T.cut T.small
  have hu := (expected_limit T.standard (by omega) hf T.L T.R).add (hv a ha)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (windows_limit T.cut T.standard T.clean (by omega) hf hl hρ hM hδ h₃) hu ?_ hh
  filter_upwards [unit_small] with u hu
  exact div_le_div_of_nonneg_right
    (windows_le hk ht hf hδ h₁ h₂ _ _) (scale_pos k hu).le


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
