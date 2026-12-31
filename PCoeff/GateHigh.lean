module

public import PCoeff.GateWeight
public import PCoeff.RayTall

/-! # Exponential bound on the contribution of large blocks -/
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

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}



variable {ρ T : ℝ}
open Real


theorem high_weight (K : Return.Cut p E J) (hs : Standard p) (hρ : 0 < ρ)
    (hM : Exponential p E J ρ) (hT : 1 ≤ Q * Hinge.size u)
    (hδ : exp 1 * δ ≤ (Speed.length E)⁻¹)
    (W : Finset (Port p E J h.chart.val)) (hW : ∀ D ∈ W, Q * Hinge.size u < roof 1 D.block) :
    ∑ D ∈ W, (pairedLaw p E J).real (D.event (h.lower δ Q u)) ≤
      2 * exp (-(ρ*(Q * Hinge.size u))) * expMass p E J ρ := by
  let B := W.image Port.block
  have hb : ∀ D ∈ W, Port.block D ∈ B := fun D hD ↦ Finset.mem_image_of_mem _ hD
  have ht : ∀ b ∈ B, Q*Hinge.size u < roof 1 b := by
    intro b hb
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hb
    exact hW D hD
  rw [← Finset.sum_fiberwise_of_maps_to hb]
  refine le_trans (Finset.sum_le_sum ?_) (Anchor.big_sum K hs hρ hM hT B ht)
  intro b _
  rw [← mul_one (∑ D ∈ W.filter (fun D ↦ Port.block D = b),
    (pairedLaw p E J).real (D.event (h.lower δ Q u)))]
  exact h.weight K hs hδ b _ (fun _ hD ↦ (Finset.mem_filter.mp hD).2)


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
