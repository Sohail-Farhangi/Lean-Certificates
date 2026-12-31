module

public import PCoeff.StripSimplex
public import PCoeff.ReverseCost
public import PCoeff.PressureBound

/-! # Linear anti-concentration for each side of a return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}


def Cut.frontPrice := ((coneVolume k).real C.br.base)⁻¹ * 8^k
def rearPrice (r : Rows (Fin k)) (A : List (Arrow (Fin k))) := 8^k / constant r A

theorem front_strip (E : Set (Block r A J n)) (hy : y i ≠ 0) (ht : 0 < t)
    (h : ∀ w ∈ E, tile w ⊆ Band.strip y i t) :
    (gauge C M).mass E k ≤ C.frontPrice * t := by
  refine (pressureBound C M _ _ h).trans ?_
  rw [coneNormal_real,Cut.frontPrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left (simplex_bound hy ht) (by positivity)

include C M hs hc

theorem rear_finite (E : Set (Block r A J n)) (hy : y i ≠ 0) (hR : 0 < t)
    (h : ∀ w ∈ E, reverseTile w ⊆ Band.strip y i t)
    (F : Finset (Block r A J n)) (hF : (F : Set _) ⊆ E) :
    (∑ w ∈ F, (gauge C M).wt k w) ≤ rearPrice r A * t := by
  have : NeZero k := C.ne
  have hu : volume (⋃ w ∈ F, region w) ≤ ENNReal.ofReal (8^k*t) := by
    refine (measure_mono ?_).trans (strip_volume hy hR)
    intro z hz
    obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨ht,hz'⟩ := region_inside C M hs w hz
    exact radial (h w (hF hw) hz') ht
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [← measureReal_def,measureReal_biUnion_finset (fun _ _ _ _ he ↦
    region_disjoint hs.1 hc n C he) (fun w _ ↦ (region_open w).measurableSet)
    (fun w hw ↦ measure_ne_top_of_subset (Set.subset_biUnion_of_mem hw)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)),ENNReal.toReal_ofReal (by positivity)] at ht
  simp_rw [region_volume C M,← Finset.mul_sum] at ht
  rwa [rearPrice,div_mul_eq_mul_div,le_div_iff₀' (constant_pos hs)]

theorem rear_strip (E : Set (Block r A J n)) (hy : y i ≠ 0) (hR : 0 < t)
    (h : ∀ w ∈ E, reverseTile w ⊆ Band.strip y i t) :
    (gauge C M).mass E k ≤ rearPrice r A * t := by
  classical
  let G := gauge C M
  have ht : (k:ℝ) ∈ Icc G.a G.b := right_mem_Icc.mpr G.ab.le
  refine le_of_tendsto (G.sums ht E).hasSum (Eventually.of_forall fun F ↦ ?_)
  have he : ∑ w ∈ F, G.term E k w = ∑ w ∈ F.filter (· ∈ E), G.wt k w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : w ∈ E <;> simp [Gauge.term,h]
  rw [he]
  exact rear_finite C M hs hc E hy hR h _ (fun _ hw ↦ (Finset.mem_filter.mp hw).2)

end Return

end PMix.Fixed
