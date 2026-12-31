module

public import PCoeff.GateEdge

/-! # Separation between ordinary and narrow labels on log-scaled rays -/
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


theorem apart_scale :
    Tendsto (fun u ↦ speedAt u / (Hazard.thin u * Axis.width η u)) (𝓝[>] 0) (𝓝 0) := by
  refine (log_power (Axis.tilt_rate (K:=1) one_pos r.lo.le)
    (neg_lt_zero.mpr r.lo) 3).congr' ?_
  filter_upwards [unit_small] with u hu
  have hs := steps_pos hu
  have hw := Axis.width_pos η hu.1
  rw [Axis.tilt,speedAt,Hazard.thin]
  field_simp

theorem apart_limit (hi : i ∉ P.rare) (hx : ∀ m, 0 < x m) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      k * (speedAt u * edgeX P K η x u P.win) ≤ Hazard.thin u * edgeX P K η x u i := by
  have hh := (r.apart_scale.const_mul (k:ℝ)).mul_const (2*x P.win)
  rw [mul_zero,zero_mul] at hh
  filter_upwards [unit_small,hh.eventually (ge_mem_nhds (hx i)),
    r.small.eventually (ge_mem_nhds zero_lt_one)] with u hu ht hw
  have hs : 0 < Hazard.thin u := pow_pos (inv_pos.mpr (steps_pos hu)) _
  have ha := Axis.width_pos η hu.1
  have he : Axis.width η u * x i ≤ edgeX P K η x u i := by
    by_cases hm : i = P.win
    · rw [hm,x_win]
      exact mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) (hx _).le
    exact (x_mid hm hi).symm.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hs.le)
  rw [x_win]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hs ha)] at ht
  linarith only [ht]

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
