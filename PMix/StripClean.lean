module

public import PMix.StripTest

/-! # Null boundaries and continuity of old floor tests -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}


theorem clean_floor (ha : a < A.chain.clock s M) :
    ∀ᵐ x ∂μ, ContinuousAt (flag ((U.stage ω s).floorSet M a)) x := by
  let V := U.stage ω s
  obtain ⟨l,hl⟩ := V.path.level_interval (even_valid _) V.cut ha
  change (U.stage ω s).floorSet M a = Ico l (l + V.width M) at hl
  rw [hl]
  have : NullSingletonClass μ := by unfold μ; infer_instance
  filter_upwards [μ.ae_ne l,μ.ae_ne (l+V.width M)] with x hx hy
  unfold ContinuousAt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fixed_Ico tendsto_const_nhds tendsto_const_nhds
    (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id) hx hy] with z hz
  change z ∈ Ico l (l+V.width M) ↔ _ at hz
  simp only [flag,indicator,hz]

theorem gap_bound (E B B' : Set ℝ) (p : Plane) : |gapTest E B B' p| ≤ 1 := by
  unfold gapTest flag indicator
  split_ifs <;> norm_num

theorem mgapTest (he : MeasurableSet E) (hb : MeasurableSet B) (hb' : MeasurableSet B') :
    Measurable (gapTest E B B') :=
  ((measurable_const.indicator he).comp measurable_fst).mul
    (((measurable_const.indicator hb).comp measurable_snd).sub
    ((measurable_const.indicator hb').comp measurable_snd))

theorem gap_clean {N : ProbabilityMeasure Plane} (h : FixedMarginals N)
    (he : ∀ᵐ x ∂μ, ContinuousAt (flag E) x)
    (hb : ∀ᵐ x ∂μ, ContinuousAt (flag B) x)
    (hb' : ∀ᵐ x ∂μ, ContinuousAt (flag B') x) :
    ∀ᵐ p ∂(N : Measure Plane), ContinuousAt (gapTest E B B') p := by
  have hf : MeasurePreserving Prod.fst (N : Measure Plane) μ :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure h.1⟩
  have hs : MeasurePreserving Prod.snd (N : Measure Plane) μ :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure h.2⟩
  filter_upwards [hf.quasiMeasurePreserving.ae he,hs.quasiMeasurePreserving.ae hb,
    hs.quasiMeasurePreserving.ae hb'] with p hp h₁ h₂
  exact (hp.comp continuousAt_fst).mul ((h₁.comp continuousAt_snd).sub (h₂.comp continuousAt_snd))

end Admitted
end PMix.Reversal.Atlas
