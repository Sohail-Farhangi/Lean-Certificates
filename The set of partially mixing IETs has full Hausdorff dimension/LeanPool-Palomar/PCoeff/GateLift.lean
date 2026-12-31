module

public import PCoeff.GateEdge

/-! # Continuity of the suspension on a ray including its degenerate end -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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


namespace Ray
variable (r : Ray K η)
include r


theorem lifted (P : Plan k) (z : Fin k → ℝ) :
    Tendsto (edgeZ P K η z) (𝓝[>] 0) (𝓝 (P.lift 0 z)) := by
  have hh : Tendsto (fun u ↦ P.rise (Axis.tilt K η u) z) (𝓝[>] 0) (𝓝 (P.rise 0 z)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [P.rise_at,Plan.vertical]
    split
    · exact r.tiny.mul_const (z i)
    exact tendsto_const_nhds
  exact ((reflect P.pivot (gather P.rare)).continuous_of_finiteDimensional.tendsto _).comp hh

theorem strict_sum (P : Plan k) (hz : ∑ i, P.lift 0 z i ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ ∑ i, edgeZ P K η z u i → 0 < ∑ i, edgeZ P K η z u i := by
  have hh := ((gather (Finset.univ : Finset (Fin k))).continuous_of_finiteDimensional.tendsto _).comp
    (r.lifted P z)
  simp only [Function.comp_def,gather_at] at hh
  exact (hh.eventually (eventually_ne_nhds hz)).mono fun _ h hv ↦ lt_of_le_of_ne hv (Ne.symm h)

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
