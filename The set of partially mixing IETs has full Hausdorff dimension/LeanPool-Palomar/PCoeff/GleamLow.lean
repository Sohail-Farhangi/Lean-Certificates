module

public import PCoeff.GleamTiny

/-! # The low-scale contribution is negligible -/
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


theorem tiny_negligible (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty) :
    Tendsto (fun u ↦ volume.real (tiny p i j w u) / scale k u) (𝓝[>] 0) (𝓝 0) := by
  have hh := early_count.mul_const (2*volume.real (bowl p))
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small,early_zero.eventually unit_small] with u hu he
  have hp := hu.1
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (tiny_bound L hk ho hu he)
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  apply (div_le_div_of_nonneg_right ht (scale_pos k hu).le).trans_eq
  have hs := steps_pos hu
  rw [show scale k u = u^(k-1)*size u from rfl]
  field_simp

end Strand

end Hinge

end Prism
end PMix.Fixed
