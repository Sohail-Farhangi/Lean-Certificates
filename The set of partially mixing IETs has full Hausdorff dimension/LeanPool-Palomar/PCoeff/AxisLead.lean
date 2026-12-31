module

public import PCoeff.AxisMono

/-! # After division by the leading power only its coefficient survives -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

theorem leading (hK : 0 < K) (hη : 0 ≤ η) (h : Clear η)
    (S : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℝ)
    (hl : l ∈ S) (hm : ∀ r ∈ S, degree η r ≤ degree η l) :
    Tendsto (fun u ↦ (∑ r ∈ S, d r * mono K η r u) / mono K η l u)
      (𝓝[>] 0) (𝓝 (d l)) := by
  have he (r) (hr : r ∈ S) :
      Tendsto (fun u ↦ d r * mono K η r u / mono K η l u)
        (𝓝[>] 0) (𝓝 (if r = l then d r else 0)) := by
    by_cases hi : r = l
    · subst r
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [unit_small] with u hu
      rw [mul_div_cancel_right₀ _ ((mono_rate hK hη l).1 u hu.1).ne']
    rw [ite_eq_right hi]
    have ht := ((mono_rate hK hη r).div (mono_rate hK hη l)).zero
      (sub_neg.mpr ((hm r hr).lt_of_ne (fun e ↦ hi (h e))))
    have hv := ht.const_mul (d r)
    rw [mul_zero] at hv
    exact hv.congr fun u ↦ (mul_div_assoc ..).symm
  have ht := tendsto_finsetSum S he
  rw [Finset.sum_ite_eq',ite_eq_left hl] at ht
  exact ht.congr fun u ↦ (Finset.sum_div ..).symm

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
