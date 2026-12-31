module

public import PCoeff.PlumeEnvelope
public import PCoeff.PlumeLimit

/-! # Finite band volumes for every admissible family -/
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

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}
namespace Plan
variable {F : ℝ → Set (Joint k)} {K : ℝ} {W : Set (Joint k)}

theorem Envelope.cost_bound (h : P.Envelope p K F) (ha : 0 < a) (hu : 0 < u) :
    volume (P.pull F K a u) ≤ ENNReal.ofReal (ceiling k) := by
  obtain ⟨t,ht,hs⟩ := h.applies ha hu
  exact (measure_mono hs).trans (full_bound P h.valid h.openSet ht.1 ht.2)

theorem Envelope.finite (h : P.Envelope p K F) (ha : 0 < a) (hu : 0 < u) :
    volume (diced P.main F a u) ≠ ∞ := by
  rw [P.back ha (div_pos (mul_pos h.positive hu) ha)]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((h.cost_bound ha hu).trans_lt ENNReal.ofReal_lt_top)).ne

theorem Envelope.uniform (h : P.Envelope p K F) (ha : 0 < a) (hu : 0 < u) :
    |bill k (diced P.main F) a u| ≤ 2*K^(k-1)*ceiling k := by
  have hk := h.positive
  rw [P.price F hk ha hu,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (h.cost_bound ha hu)).trans_eq (ENNReal.toReal_ofReal (ceiling_nn k))) (by positivity)

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
