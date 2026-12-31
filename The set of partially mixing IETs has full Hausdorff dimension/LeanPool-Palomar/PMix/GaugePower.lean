module

public import PMix.GaugeReturn

/-! # A single bounded power works at every real time -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] [IsProbabilityMeasure ν]

theorem Separated.power (h : Separated m ν) (hv : ∀ t, MeasurePreserving (T.move t) m m)
    (hm : ∀ t, MeasurePreserving (T.together.move t) ν ν)
    (he : ErgodicLaw (fun t ↦ ⇑(T.together.move t)) ν) :
    ∃ d > 0, ∀ {A : ℝ → X → ℂ} {B : ℕ → ℝ → X → ℂ} {H : ℕ → X → ℂ},
      Rescaling m T A B H → Good ν A d → (∃ᶠ j in atTop, Good ν (B j) d) →
      ∃ k : ℕ, 0 < k ∧ ∀ t, meanError m (fun x ↦ A t x ^ k) < 1/2 := by
  obtain ⟨d,hd,hg⟩ := h.frequent (T:=T) hm he (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨d,hd,?_⟩
  intro A B H R ha hf
  obtain ⟨k,hk,hr⟩ := hg R ha hf
  refine ⟨k,hk,?_⟩
  intro t
  obtain ⟨j,hj,ht⟩ := (hr.and_eventually
    ((R.thin t).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))).exists
  have hu := (R.gauge j).pow k
  have hl := shift_bound (T:=T) hu.1 hu.2 hj hv t
  refine (powered_error (T:=T) (hv t).measurable (R.old t) (R.new j t)
    (R.gauge j) (R.comm j t) k).trans_lt ?_
  linarith only [hl,ht]

end PMix.Twist
