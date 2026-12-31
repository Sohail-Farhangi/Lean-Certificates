module

public import PCoeff.GateEnclose
public import PCoeff.PlumeVanish
public import PCoeff.PlumeEnvelope

/-! # Removing the endpoint alarms within one ray -/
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



theorem noisy_zero (hK : 1 ≤ K) (hQ : 0 < Q) (hη : η ∈ Ico (0:ℝ) 1)
    (hc : P.Envelope q K F) (hn : ∀ u, 0 < u → ∀ y ∈ F u, Noisy p Q u y) :
    Tendsto (fun u ↦ volume.real (P.pull F K (Axis.width η u) u)) (𝓝[>] 0) (𝓝 0) := by
  apply Plume.vanish_by_parts P hc.valid hc.openSet _ (fun u ↦ hc.measurable _ _)
    (unit_small.mono fun _ hu ↦ hc.applies (Axis.width_pos η hu.1) hu.1)
  intro n
  obtain ⟨R,hR,hb⟩ := bounded_bin k n
  have hz : Tendsto (fun u ↦ volume (chunk (P.pull F K (Axis.width η u) u) n))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (canopy_zero p P hR hK hQ hη) (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [unit_small] with u hu
    apply measure_mono
    rintro ⟨x,z⟩ ⟨hy,hb'⟩
    obtain ⟨hx,hz⟩ := hb _ (disjointed_subset _ _ hb')
    exact enclose hc.positive hu.1 hR hx hz (hn u hu.1 _ hy.1)
  simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
    (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp hz

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
