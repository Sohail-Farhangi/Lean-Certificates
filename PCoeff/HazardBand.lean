module

public import PCoeff.HazardRisk
public import PCoeff.GleamLimits

/-! # The future-alarm event is negligible on all the dyadic scales together -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge Hinge.Strand
variable {Q : ℝ}

def alarmed (p : Rows (Fin k)) (i j w : Fin k) (Q u : ℝ) :=
  globe p i j w u ∩ risk p Q u

theorem alarmed_meas (p : Rows (Fin k)) (i j w : Fin k) (Q u : ℝ) :
    MeasurableSet (alarmed p i j w Q u) :=
  (globe_meas ..).inter ((alarm_meas ..).preimage measurable_fst)

theorem alarmed_band (L : Fan p i j w) (hk : 3 ≤ k)
    (ho : (interior (Suspend.cone p)).Nonempty) (ha : 0 < a) (hu : 0 < u) :
    Strand.bill k (diced i (alarmed p i j w Q)) a u ≤
      2 * volume.real (exposed p i j w Q a u) := by
  rw [bill_general L (by omega) ha hu]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply measureReal_mono
  · exact fun _ h ↦ ⟨globe_crop L hk ho hu a ⟨h.1.1,h.2⟩,h.1.2⟩
  exact measure_ne_top_of_subset (show exposed p i j w Q a u ⊆ bowl p from
    fun _ h ↦ facets_bowl L ha hu h.1) (bowl_finite L.valid ho).ne

theorem alarmed_regular (L : Fan p i j w) (hk : 3 ≤ k)
    (ho : (interior (Suspend.cone p)).Nonempty) (hQ : 0 < Q) :
    PerBand (Strand.bill k (diced i (alarmed p i j w Q))) 0 := by
  constructor
  · refine ⟨2 * volume.real (bowl p),by positivity,fun a u ha hu ↦ ?_⟩
    have hn : 0 ≤ Strand.bill k (diced i (alarmed p i j w Q)) a u :=
      div_nonneg measureReal_nonneg (by positivity)
    rw [sub_zero,abs_of_nonneg hn]
    exact (alarmed_band L hk ho ha hu).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (fun _ h ↦ facets_bowl L ha hu h.1)
        (bowl_finite L.valid ho).ne) (by norm_num))
  intro a u hc
  have ht : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.tiny,Eventually.of_forall hc.small⟩
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [ht.eventually (risk_small L ho hQ (half_pos he)),
    hc.lim.eventually (gt_mem_nhds zero_lt_one),hc.rel.eventually (gt_mem_nhds zero_lt_one)]
    with n hn ha hu
  have hm := hn (a n) ((div_lt_one (hc.pos n)).mp hu).le ha.le
  have hn' : 0 ≤ Strand.bill k (diced i (alarmed p i j w Q)) (a n) (u n) :=
    div_nonneg measureReal_nonneg (pow_pos (hc.small n) _).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn']
  exact (alarmed_band L hk ho (hc.pos n) (hc.small n)).trans_lt (by linarith)

end Hazard
end Prism
end PMix.Fixed
