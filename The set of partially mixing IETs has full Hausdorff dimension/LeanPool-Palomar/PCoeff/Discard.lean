module

public import PCoeff.Vanish
public import PCoeff.SmallSignal

/-! # Eliminating faster components without a Poisson law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}


theorem vanishing (S : Section k) (hk : 4 ≤ k)
    (h : Tendsto (fun u ↦ S.gauge.Z (S.tests u).safe S.gauge.b (spanLength k 1 u))
      (𝓝[>] 0) (𝓝 0)) (ht : 0 < t) :
    S.belowOne t := by
  have hB : 0 < (1:ℝ) := zero_lt_one
  have he := ((h.mul (S.span_exp hk hB t S.gauge.cap)).add
    (span_tiny hk hB)).const_mul (2*S.gauge.K)
  rw [zero_mul,zero_add,mul_zero] at he
  filter_upwards [S.tilt_mem hk ht,S.half_strip hk t,S.data.estimates,
    he.eventually (gt_mem_nhds zero_lt_one)] with u hu hh he' h'
  let n := spanLength k 1 u
  let hp := Ico_subset_Icc_self hu
  refine ⟨n,steps_pos _ _ _,lt_of_le_of_lt ((he'.estimate _ hp).gap n) (lt_of_le_of_lt ?_ h')⟩
  exact mul_le_mul_of_nonneg_left (S.gauge.fast_part hp hh ((S.tests u).safe n))
    (mul_nonneg (by norm_num) (zero_le_one.trans S.gauge.K_ge))

theorem discard (S : Section k) [MeasurableSpace S.states]
    {μ : Measure S.states} [IsProbabilityMeasure μ] (hk : 4 ≤ k)
    (V : Volumes μ S.gauge S.tests)
    (J : ℝ → Set (Word S.alphabet 1))
    (hm : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, MeasurableSet (deleted (S.tests u) (J u) i))
    (hd : Tendsto (fun u ↦ S.gauge.mass (J u) S.gauge.b / scale k u) (𝓝[>] 0) atTop)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n, (S.tests u).safe n ⊆ keep (J u) n)
    (ht : 0 < t) : S.belowOne t := by
  refine S.vanishing hk ?_ ht
  have h := (V.vanish (unit_small.mono fun _ h ↦ scale_pos _ h) hm hd).const_mul V.hi
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 0)) h
    (Eventually.of_forall fun _ ↦ S.gauge.mass_nn _ _) ?_
  filter_upwards [hs] with u hu
  let n := spanLength k 1 u
  refine (S.gauge.mass_subset (right_mem_Icc.mpr S.gauge.ab.le) (hu n)).trans ?_
  have hb := V.above u n 0 (keep (J u) n)
  rw [kept] at hb
  exact hb

end Section

end PMix.Fixed
