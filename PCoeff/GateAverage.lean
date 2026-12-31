module

public import PCoeff.AxisAsymptotic

/-! # A vanishing test via the discretized logarithmic integral -/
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


variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



theorem average_zero (hc : P.Envelope p K F)
    (ht : ∀ η ∈ Ico (0:ℝ) 1, Axis.Clear η →
      Tendsto (fun u ↦ volume.real (P.pull F K (Axis.width η u) u)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u ↦ volume.real (F u) / scale k u) (𝓝[>] 0) (𝓝 0) := by
  let g (u : ℝ) (m : ℕ) := bill k (diced P.main F) (point u m) u
  have hh := Axis.integrate (g:=g) (K:=2*K^(k-1)*Plume.ceiling k) (h:=fun _ ↦ 0)
    (unit_small.mono fun u hu m ↦ hc.uniform (mul_pos hu.1 (by positivity)) hu.1)
    (by
      intro η hη he
      have hv := (ht η hη he).const_mul (2*K^(k-1))
      rw [mul_zero] at hv
      refine hv.congr' ?_
      filter_upwards [unit_small] with u hu
      exact (P.price F hc.positive (Axis.width_pos η hu.1) hu.1).symm)
  have ht' := hh.mul Axis.step_plus
  rw [integral_zero,zero_mul] at ht'
  refine ht'.congr' ?_
  filter_upwards [unit_small] with u hu
  exact (Axis.recover P F u).trans (diced_sum (i:=P.main) F (hc.meas u)
    (fun _ ha ↦ hc.finite ha hu.1) hu (fun y hy ↦ (hc.wide u hu.1 y hy).1)).symm

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
