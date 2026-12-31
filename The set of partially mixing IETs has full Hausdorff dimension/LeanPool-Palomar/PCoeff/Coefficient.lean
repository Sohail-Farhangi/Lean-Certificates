module

public import PCoeff.SectionLaw
public import PCoeff.RateTransition

/-! # The leading pressure coefficient from geometric input -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}


variable [MeasurableSpace S.states] {μ : Measure S.states} [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

structure Hits (μ : Measure S.states) (κ : ℝ) where
  C : ℝ
  h : ℝ → ℝ
  cp : 0 ≤ C
  pos : 0 < κ
  same : ∀ u, (S.tests u).letters = (S.tests 0).letters
  single : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (mark (S.tests u) 0 i) ≤ C*scale k u
  stationary : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : ℕ, μ.real {x | (S.tests u).hit x i} = h u
  limit : Tendsto (fun u ↦ h u / scale k u) (𝓝[>] 0) (𝓝 κ)

theorem coefficient [Countable S.alphabet] (hk : 4 ≤ k)
    (V : Volumes μ S.gauge S.tests) (P : SectionLaw μ ν (S.tests 0) k)
    (H : Hits (S := S) μ κ) :
    let c := κ / (2*S.gauge.rateCut)
    0 < c ∧ (∀ t, 0 < t → t < c → S.belowOne t) ∧
    (∀ t, c < t → S.aboveOne t) := by
  have hmix := V.mixing 0 P.local_estimate
  have F : Frequency μ S.tests (scale k) κ := {
    C := H.C
    K := V.K
    e := best μ (S.tests 0)
    h := H.h
    cp := H.cp
    kp := H.pos.le
    mix := fun u ↦ by rw [H.same u]; exact hmix
    hz := H.single
    stationary := H.stationary
    asymptotic := H.limit }
  exact ⟨div_pos H.pos (mul_pos (by norm_num) (S.gauge.rate_pos S.data)),
    S.rate_transition hk F V H.pos⟩

end Section

end PMix.Fixed
