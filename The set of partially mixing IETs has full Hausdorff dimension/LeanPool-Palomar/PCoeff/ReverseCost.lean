module

public import PCoeff.RegionTile
public import PCoeff.RayVolume

/-! # A local bound for any set of reverse words -/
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


def reverseCost (r : Rows (Fin k)) (A : List (Arrow (Fin k))) :=
  (2*6^k:ℝ) / constant r A

include C M hs hc

theorem back_finite (E : Set (Block r A J n)) (x : Space k) {R : ℝ} (hR : 0 < R)
    (h : ∀ w ∈ E, ∀ y ∈ reverseTile w, ‖y-x‖ ≤ R)
    (F : Finset (Block r A J n)) (hF : (F : Set _) ⊆ E) :
    (∑ w ∈ F, (gauge C M).wt k w) ≤ reverseCost r A * R^(k-1) := by
  have : NeZero k := C.ne
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 2) C.rank
  have hu : volume (⋃ w ∈ F, region w) ≤ ENNReal.ofReal (2*6^k*R^(k-1)) := by
    refine ray_volume hk x hR ?_
    intro z hz
    obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨ht,hz'⟩ := region_inside C M hs w hz
    exact ⟨_,norm_of_base hs (reverse_inside C hs w hz'),h w (hF hw) _ hz',
      total r z,⟨ht.1.le,ht.2⟩,(unit_rep ht.1).symm⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [← measureReal_def,measureReal_biUnion_finset (fun _ _ _ _ he ↦
    region_disjoint hs.1 hc n C he) (fun w _ ↦ (region_open w).measurableSet)
    (fun w hw ↦ measure_ne_top_of_subset (Set.subset_biUnion_of_mem hw)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)),ENNReal.toReal_ofReal (by positivity)] at ht
  simp_rw [region_volume C M,← Finset.mul_sum] at ht
  rwa [reverseCost,div_mul_eq_mul_div,le_div_iff₀' (constant_pos hs)]

theorem back_volume (E : Set (Block r A J n)) (x : Space k) (R : ℝ) (hR : 0 < R)
    (h : ∀ w ∈ E, ∀ y ∈ reverseTile w, ‖y-x‖ ≤ R) :
    (gauge C M).mass E k ≤ reverseCost r A * R^(k-1) := by
  classical
  let G := gauge C M
  have ht : (k:ℝ) ∈ Icc G.a G.b := right_mem_Icc.mpr G.ab.le
  refine le_of_tendsto (G.sums ht E).hasSum (Eventually.of_forall fun F ↦ ?_)
  have he : ∑ w ∈ F, G.term E k w = ∑ w ∈ F.filter (· ∈ E), G.wt k w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : w ∈ E <;> simp [Gauge.term,h]
  rw [he]
  exact back_finite C M hs hc E x hR h _ (fun _ hw ↦ (Finset.mem_filter.mp hw).2)

end Return

end PMix.Fixed
