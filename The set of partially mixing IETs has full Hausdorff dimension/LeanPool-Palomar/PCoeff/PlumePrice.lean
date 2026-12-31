module

public import PCoeff.PlumeBack
public import PCoeff.PlumeCeiling
public import PCoeff.MeshDiced

/-! # The scaled volume cost of a band -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

namespace Plan
variable (P : Plan k)

def pull (F : ℝ → Set (Joint k)) (K a u : ℝ) :=
  P.chart a (K*u/a) ⁻¹' diced P.main F a u

theorem price (F : ℝ → Set (Joint k)) {K : ℝ} (hk : 0 < K) (ha : 0 < a) (hu : 0 < u) :
    bill k (diced P.main F) a u = 2*K^(k-1) * volume.real (P.pull F K a u) := by
  have ht := div_pos (mul_pos hk hu) ha
  rw [bill,measureReal_def,P.back ha ht,mul_div_cancel₀ _ ha.ne',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),div_eq_iff (by positivity),mul_pow]
  rw [pull,measureReal_def]
  ring

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
