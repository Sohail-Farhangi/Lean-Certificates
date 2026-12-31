module

public import PCoeff.GateWindows
public import PCoeff.GateUpper

/-! # Two remaining estimates suffice for convergence under solitude -/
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


open Site
theorem cutoff (K : Return.Cut p E J) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ δ < b * (Speed.length E)⁻¹ ^ 2 ∧
      Real.exp 1 * δ ≤ (Speed.length E)⁻¹ := by
  have hh := fee_pos K
  let t := min b (min (b * (Speed.length E)⁻¹ ^ 2)
    (((Speed.length E)⁻¹) / Real.exp 1))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,hd⟩ := exists_between ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  exact ⟨δ,hδ,h₁.le,h₂,(le_div_iff₀' (Real.exp_pos _)).mp h₃.le⟩


open Peak.Channeled.Spot

def Vanishing (T : Shining π) :=
  ∀ a : ℝ, 0 < a → Tendsto (massRatio T.row T.L T.R (fun u ↦ burst T.toChanneled u a))
    (𝓝[>] 0) (𝓝 0)

theorem convergence (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hf : Solitary T.row)
    (hl : ∀ g : Site T.row, g.FullSignal) (hv : Vanishing T) :
    Tendsto (hitRatio T) (𝓝[>] 0) (𝓝 (coefficient T.row T.L T.R)) := by
  obtain ⟨a,ha,hh⟩ := upper hk ht hf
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
