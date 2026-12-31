module

public import PCoeff.GateRegular
public import PCoeff.SpanBox
public import PCoeff.AxisRules

/-! # Near-cancellation volume vanishes on every interior logarithmic ray -/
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


open Hazard.Span

theorem crop_vanish (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hR : 0 < R) (hK : 1 ≤ K) (hQ : 0 < Q) (hη : η ∈ Ico (0:ℝ) 1) :
    Tendsto (fun u ↦ volume (cropCap p P φ (Axis.width η u) (Axis.tilt K η u)
      (Hazard.rangeAt Q u) (Hazard.thin u) R)) (𝓝[>] 0) (𝓝 0) := by
  have hr := (ENNReal.continuous_ofReal.tendsto _).comp ((((Hazard.dcost_zero k Q).const_mul ((2:ℝ)^k)).const_mul (R^k)).mul_const
    ((2*R)^k))
  simp only [mul_zero,zero_mul,ENNReal.ofReal_zero] at hr
  have hw := (Axis.width_rate hη.1).zero (sub_neg.mpr hη.2)
  have hu : Tendsto (fun u : ℝ ↦ K*u) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hh.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [unit_small,hw.eventually (ge_mem_nhds zero_lt_one),
    hu.eventually (ge_mem_nhds (show (0:ℝ) < 2 by norm_num))] with u hu ha ht
  have hlo : u ≤ Axis.width η u := le_mul_of_one_le_right hu.1.le (one_le_pow₀ (by norm_num))
  have hhi : Axis.width η u * Axis.tilt K η u ∈ Icc u 2 := by
    rw [Axis.tilt,mul_div_cancel₀ _ (Axis.width_pos η hu.1).ne']
    exact ⟨le_mul_of_one_le_left hu.1.le hK,ht⟩
  simp only [Function.comp_apply]
  rw [← mul_assoc ((2:ℝ)^k)]
  exact compact_volume p P φ hu.1 hlo ha hhi (Hazard.range_one hQ hu) (sq_nonneg _) hR

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
