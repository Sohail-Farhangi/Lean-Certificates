module

public import PCoeff.RayBroad

/-! # A polynomial error is negligible compared to the logarithmic scale -/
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
open Mosaic Thread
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

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}

variable {ρ T : ℝ}
open Real


theorem polynomial (hk : 1 ≤ k) (c : ℝ) :
    Tendsto (fun u : ℝ ↦ 2 * u^k * c / scale k u) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hh.mul size_top.inv_tendsto_atTop).const_mul (2*c)
  simp only [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  have he : u^k = u^(k-1) * u := by rw [← pow_succ,Nat.sub_add_cancel hk]
  change 2*c*(u*(Real.log (1/u))⁻¹) = _
  have hp := hu.1
  have hl := Real.log_pos ((one_lt_div hu.1).mpr hu.2)
  rw [he,scale]
  field_simp

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
