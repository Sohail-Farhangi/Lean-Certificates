module

public import PCoeff.IncidenceFog

/-! # Avoiding any finite list of small-cost open events -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {U : ℕ → Set (Space k × Space k)} {N : ℕ}


theorem finite_good (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R)
    (h : Charged μ ν X B M L n)
    (hU : ∀ j, ∀ᶠ m : ℕ in atTop, (fog μ ν B m).real (U j) ≤ C*(1/2)^j)
    (hC : 0 ≤ C) (hl : C*2 < L) (s : Finset ℕ) (a : ℕ) :
    ∃ z ∈ X ×ˢ Y, |B z.1 z.2| < width a ∧ ∀ j ∈ s, z ∉ U j := by
  have hp := width_zero.eventually (eventually_lt_nhds (width_pos a))
  obtain ⟨m,hm,hb,hg⟩ := ((eventually_ge_atTop n).and
    (hp.and ((eventually_all_finset s).mpr fun j _ ↦ hU j))).exists
  by_contra! hn
  have he : univ =ᵐ[fog μ ν B m] ⋃ j ∈ s, U j := by
    filter_upwards [fog_ae hX hY] with z hz
    obtain ⟨j,hj,he⟩ := hn z hz.1 (hz.2.trans hb)
    exact propext ⟨fun _ ↦ mem_iUnion₂.mpr ⟨j,hj,he⟩,fun _ ↦ trivial⟩
  have hf := h.2 m hm
  rw [← fog_total,measureReal_congr he] at hf
  have ht := (measureReal_biUnion_finset_le (μ:=fog μ ν B m) s U).trans (Finset.sum_le_sum hg)
  rw [← Finset.mul_sum] at ht
  exact lt_irrefl _ (hf.trans_le (ht.trans ((mul_le_mul_of_nonneg_left
    ((summable_geometric_two.sum_le_tsum s (fun i _ ↦ by positivity)).trans_eq
    tsum_geometric_two) hC).trans hl.le)))

end Incidence

end PMix.Fixed
