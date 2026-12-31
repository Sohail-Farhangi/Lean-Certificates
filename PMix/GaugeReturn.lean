module

public import PMix.GaugeError

/-! # A recurrent pair bound forces a single-surface power bound -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
variable {A : ℝ → X → ℂ} {B : ℕ → ℝ → X → ℂ} {H : ℕ → X → ℂ}

structure Rescaling (m : Measure X) (T : Motion X) (A : ℝ → X → ℂ)
    (B : ℕ → ℝ → X → ℂ) (H : ℕ → X → ℂ) : Prop where
  old : ∀ t, IsPhase (A t)
  new : ∀ j t, IsPhase (B j t)
  gauge : ∀ j, IsPhase (H j)
  comm : ∀ j t x, A t x * H j x = H j (T.move t x) * B j t x
  thin : ∀ t, Tendsto (fun j ↦ m.real (seams (B j t))) atTop (𝓝 0)

def Good (ν : Measure (X × X)) (A : ℝ → X → ℂ) (d : ℝ) :=
  ∀ t, diff ν (A t) ≤ d

theorem Separated.frequent (h : Separated m ν)
    (hm : ∀ t, MeasurePreserving (T.together.move t) ν ν)
    (he : ErgodicLaw (fun t ↦ ⇑(T.together.move t)) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ {A : ℝ → X → ℂ} {B : ℕ → ℝ → X → ℂ} {H : ℕ → X → ℂ},
      Rescaling m T A B H → Good ν A d → (∃ᶠ j in atTop, Good ν (B j) d) →
      ∃ k : ℕ, 0 < k ∧ ∃ᶠ j in atTop,
        diff (m.prod m) (fun x ↦ H j x ^ k) < ε := by
  obtain ⟨N,d,hd,hp⟩ := h.ratio (T:=T) hm he hε
  refine ⟨d/2,half_pos hd,?_⟩
  intro A B H R ha hf
  have hu : ∃ᶠ j in atTop, ∃ k : Fin (N+1), 0 < k.val ∧
      diff (m.prod m) (fun x ↦ H j x ^ k.val) < ε := by
    refine hf.mono ?_
    intro j hj
    have hv (t : ℝ) : variation ν T.together (pairPhase (H j)) t ≤ d := by
      refine (gauge_variation (T:=T) (hm t).measurable (R.old t) (R.new j t)
        (R.gauge j) (R.comm j t)).trans ?_
      linarith only [ha t,hj t]
    obtain ⟨k,hk,hkn,hh⟩ := hp _ (R.gauge j).1 (R.gauge j).2 hv
    exact ⟨⟨k,by omega⟩,hk,hh⟩
  obtain ⟨k,hk⟩ := frequently_exists.mp hu
  exact ⟨k.val,hk.exists.choose_spec.1,hk.mono fun _ hj ↦ hj.2⟩

end PMix.Twist
