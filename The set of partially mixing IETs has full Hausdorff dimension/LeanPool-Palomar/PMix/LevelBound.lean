module

public import PMix.LevelAlphabet

/-! # Transferring the difference estimate to the original interval -/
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


def readWeight (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (f : Graph → ℝ) :=
  f ∘ observe U ω j k

include A in
theorem readWeight_int (j k : ℕ) (hf : Mask f) :
    Integrable (readWeight U ω j k f) (μ.prod μ) := by
  apply Integrable.of_bound (hf.meas.comp (A.obs_mp j k).measurable).aestronglyMeasurable 1
  exact .of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf.bound _

include A in
theorem oscill_old (j k : ℕ) (hf : Mask f) (t : ℝ) :
    oscill U ω j k f t =
      ∫ p, phase (t * oldGap U ω j k p) * readWeight U ω j k f p ∂μ.prod μ := by
  have hp := A.obs_mp j k
  have hm : Measurable (fun p ↦ phase (t * levelDiff U ω j p) * f p) :=
    ((phase_level_cont (U := U) (ω := ω) j).measurable.comp
      (measurable_const.prodMk measurable_id)).mul (Complex.continuous_ofReal.measurable.comp hf.meas)
  rw [oscill,← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

abbrev pullRep (U : Atlas n) (ω : ℕ → Fin U.L.m) := rep (evenOrder n) (U.family.normalized ω)

def energy (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (f : Graph → ℝ)
    (E : Set ℝ) :=
  4 * ∫ t, ‖oscill U ω j k f t‖ ∂(law (pullRep U ω) (event E)).restrict (Ioo 0 1)

include A in
theorem old_bound (j k : ℕ) (hf : Mask f) (E : Set ℝ) (v : V) (hv : ‖v‖ ≤ 1)
    (a : ℤ) (G : Plane → ℝ) (he : ∀ p ∈ squareUnit, ∀ d : ℤ, oldGap U ω j k p = d →
      readWeight U ω j k f p ≠ 0 → (G p : ℂ) = matrixEntry (pullRep U ω) v (event E) (a+d)) :
    (∫ p, readWeight U ω j k f p * G p ∂μ.prod μ)^2 ≤ energy U ω j k f E :=
  grouped_bound (pullRep U ω) (A.readWeight_int j k hf) (A.oldGap_meas j k)
    (square_full.mono fun _ hp ↦ A.oldGap_mem j k hp) v _ hv a G
    (square_full.mono he) _ (A.oscill_old j k hf) (oscill_bound j k hf)

end Admitted
end PMix.Reversal.Atlas
