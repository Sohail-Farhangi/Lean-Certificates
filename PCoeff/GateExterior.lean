module

public import PCoeff.GateEdge

/-! # All exterior widths decay faster than negative powers of the logarithm -/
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


theorem ordinary (hi : i ≠ P.win) (x : Fin k → ℝ) (N : ℕ) :
    Tendsto (fun u ↦ Hinge.size u^N * edgeX P K η x u i) (𝓝[>] 0) (𝓝 0) := by
  have hh := (log_power (Axis.width_rate r.lo.le) (sub_neg.mpr r.hi) N).mul_const (x i)
  rw [zero_mul] at hh
  by_cases hm : i ∈ P.rare
  · have ht := hh.mul r.tiny
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [unit_small] with u hu
    rw [x_rare hm hu.1,Axis.tilt]
    have := Axis.width_pos η hu.1
    field_simp
  exact hh.congr fun _ ↦ by rw [x_mid hi hm,mul_assoc]

theorem exterior (hi : i ≠ P.win) (x : Fin k → ℝ) :
    Tendsto (fun u ↦ edgeX P K η x u i) (𝓝[>] 0) (𝓝 0) := by
  simpa only [pow_zero,one_mul] using r.ordinary hi x 0

theorem toll (hi : i ≠ P.win) (x : Fin k → ℝ) :
    Tendsto (fun u ↦ speedAt u * edgeX P K η x u i/u) (𝓝[>] 0) (𝓝 0) := by
  refine (r.ordinary hi x 1).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [pow_one,speedAt,mul_assoc,mul_div_cancel_left₀ _ hu.1.ne']

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
