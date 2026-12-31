module

public import PCoeff.GateCrop
public import PCoeff.AxisGeneric

/-! # Power decay dominates each fixed power of the logarithm -/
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



theorem log_rate : Axis.Rate (fun u ↦ max 1 (Hinge.size u)) 0 := by
  refine ⟨fun _ _ ↦ zero_lt_one.trans_le (le_max_left _ _),?_⟩
  refine (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp size_top).congr' ?_
  filter_upwards [size_top.eventually (eventually_ge_atTop 1)] with u hu
  rw [max_eq_right hu]
  rfl

theorem log_power {f : ℝ → ℝ} (hf : Axis.Rate f c) (hc : c < 0) (N : ℕ) :
    Tendsto (fun u ↦ Hinge.size u ^ N * f u) (𝓝[>] 0) (𝓝 0) := by
  refine (((log_rate.pow N).mul hf).zero (by simpa using hc)).congr' ?_
  filter_upwards [size_top.eventually (eventually_ge_atTop 1)] with u hu
  rw [max_eq_right hu]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
