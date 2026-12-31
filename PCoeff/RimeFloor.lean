module

public import PCoeff.RimeDepth

/-! # The main label dominates every logarithmic multiple of the error on a ray -/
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


namespace Rime
variable {N₀ : ℕ}


theorem floor (r : Ray K η) (h : P.main ∈ C) (N₀ : ℕ) (x : Space k) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (∀ m, 0 < edgeX P K η x u m) →
      Open P.win C N₀ u (edgeX P K η x u) := by
  by_cases hx : ∀ m, 0 < x m
  · have h₀ := (log_power (Axis.tilt_rate (K:=1) one_pos r.lo.le)
      (neg_lt_zero.mpr r.lo) N₀).mul_const (2*x P.win)
    rw [zero_mul] at h₀
    filter_upwards [unit_small,h₀.eventually (gt_mem_nhds (hx P.main))] with u hu hl _
    refine ⟨_,h,?_⟩
    rw [x_win,x_mid P.ne P.away]
    change Hinge.size u ^ N₀ * Axis.tilt 1 η u * (2*x P.win) < x P.main at hl
    rw [Axis.tilt,one_mul] at hl
    have h₁ := Axis.width_pos η hu.1
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ h₁,mul_comm (x P.main)] at hl
    exact hl
  filter_upwards [unit_small] with u hu h'
  exact (hx (r.base P hu.1 h')).elim

end Rime
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
