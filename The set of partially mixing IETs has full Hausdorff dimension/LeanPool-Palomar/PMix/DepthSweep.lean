module

public import PMix.TubeSpill
public import PMix.TubePayoff
public import PMix.DepthGap
public import PMix.SlideRight

/-! # The short central sweep corresponding to a fixed-depth window -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def sweep (i : ℕ) (s : ℝ) : (z.C A 0).Points → (z.C A 0).Points :=
  (z.C A 0).V.move (z.scale i * s)

theorem scale_meas {Y : Type*} [MeasurableSpace Y] (T : ℝ → Y → Y)
    (hm : Measurable (fun q : Y × ℝ ↦ T q.2 q.1)) (c : ℝ) :
    Measurable (fun q : Y × ℝ ↦ T (c*q.2) q.1) :=
  hm.comp (show Measurable (fun q : Y × ℝ ↦ (q.1,c*q.2))
      from measurable_fst.prodMk (measurable_const.mul measurable_snd))

theorem msweep (i : ℕ) :
    Measurable (fun q : (z.C A 0).Points × ℝ ↦ z.sweep A i q.2 q.1) :=
  scale_meas (fun t ↦ ⇑((z.C A 0).V.move t)) (z.C A 0).vertical_joint (z.scale i)

theorem sweep_mp (i : ℕ) (s : ℝ) :
    MeasurePreserving (z.sweep A i s) (z.C A 0).area (z.C A 0).area :=
  (z.C A 0).v_area _

theorem sweep_tends (p : (z.C A 0).Points) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun i ↦ (z.C A 0).read (z.sweep A i s p)) atTop (𝓝 ((z.C A 0).read p)) := by
  rcases hs.eq_or_lt with rfl | h
  · simp [sweep,(z.C A 0).V.zero]
  have hf := (z.scale_limit A).mul_const s
  rw [zero_mul] at hf
  have ht := (z.C A 0).read_right p (fun i ↦ mul_pos (z.down A i).pos h) hf
  rw [(z.C A 0).V.zero] at ht
  exact ht

theorem sweep_spill {Q : Set (z.C A 0).Points} (hq : MeasurableSet Q)
    (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ i in atTop, ((z.C A 0).area.prod volume).real (spill (z.sweep A i) Q L) < ε := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  exact spill_small (z.msweep A) (z.sweep_mp A) (z.C A 0).embed (z.sweep_tends A) hq hl he

end Depth
end PMix.Reversal.Atlas
