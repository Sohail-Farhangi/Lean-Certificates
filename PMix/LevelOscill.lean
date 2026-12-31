module

public import PMix.LevelChange
public import PMix.PlanLimit

/-! # Shift identity for the weighted characteristic function -/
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


def oscill (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (f : Graph → ℝ) (t : ℝ) :=
  ∫ p, phase (t * levelDiff U ω j p) * f p ∂(seen U ω j k : Measure Graph)

theorem phase_level_cont (j : ℕ) :
    Continuous (fun x : ℝ × Graph ↦ phase (x.1 * levelDiff U ω j x.2)) := by
  unfold phase levelDiff gapY
  fun_prop

theorem oscill_meas (j k : ℕ) (h : Mask f) : Measurable (oscill U ω j k f) :=
  (((phase_level_cont (U := U) (ω := ω) j).measurable.mul
    (Complex.continuous_ofReal.measurable.comp (h.meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right'
      (ν := (seen U ω j k : Measure Graph))).measurable

theorem oscill_bound (j k : ℕ) (h : Mask f) (t : ℝ) : ‖oscill U ω j k f t‖ ≤ 1 := by
  unfold oscill
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · exact .of_forall fun p ↦ by
      rw [norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact h.bound p
  simp

include A in
theorem seen_valid (j k : ℕ) :
    ∀ᵐ p ∂(seen U ω j k : Measure Graph), p.1 ∈ domain (U.wAt ω j) (U.rAt ω j) ∧
      p.2 ∈ domain (U.wAt ω j) (U.rAt ω j) := by
  have ht : ∀ᵐ p ∂(panel U ω j : Measure Plane), p ∈ domain (U.wAt ω j) (U.rAt ω j) := by
    rw [A.panel_eq]
    exact ae_restrict_mem (domain_meas _ _)
  have hf : MeasurePreserving Prod.fst (seen U ω j k : Measure Graph) (panel U ω j : Measure Plane) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure (A.seen_marginals j k).1⟩
  have hg : MeasurePreserving Prod.snd (seen U ω j k : Measure Graph) (panel U ω j : Measure Plane) :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure (A.seen_marginals j k).2⟩
  exact (hf.quasiMeasurePreserving.ae ht).and (hg.quasiMeasurePreserving.ae ht)

include A in
theorem oscill_shift (j k : ℕ) (h : Mask f) (t : ℝ) (r : ℚ) :
    (∫ p, phase (t*levelDiff U ω j p) * weighted U ω j f (record (U.roofAt ω j) t,p) r
      ∂(seen U ω j k : Measure Graph)) = oscill U ω j k f t := by
  have hm := A.march_preserves j k r
  have hs := ((phase_level_cont (U := U) (ω := ω) j).measurable.comp
    (measurable_const (a := t) |>.prodMk (measurable_id (α := Graph)))).mul
      (Complex.continuous_ofReal.measurable.comp h.meas)
  have he := integral_map hm.measurable.aemeasurable
    (hs.aestronglyMeasurable (μ := (seen U ω j k : Measure Graph).map (march U ω r j)))
  rw [hm.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [A.seen_valid j k] with p hp using A.phase_change j r t hp.1 hp.2

end Admitted
end PMix.Reversal.Atlas
