module

public import PMix.CountChart
public import PMix.TwistForward

/-! # Twisted graph observables at the finite stages -/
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


structure Mask (f : Graph → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ p, |f p| ≤ 1

structure Masks (J : ProbabilityMeasure Graph) (b : ℕ → ℕ) (F : ℕ → Graph → ℝ)
    (f : Graph → ℝ) : Prop where
  now : ∀ j, Mask (F j)
  thenMask : Mask f
  off : ∀ p : Graph, p.1 = p.2 → f p = 0
  approach : ∀ᵐ p ∂(J : Measure Graph), Weak.Approaches (F ∘ b) f p

def weighted (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) (f : Graph → ℝ)
    (p : Book (n+2) × Graph) (q : ℚ) : ℂ :=
  p.1 (crossNow U ω q j p.2.1) * conj (p.1 (crossNow U ω q j p.2.2)) *
    f (march U ω q j p.2)

include A in
theorem weighted_meas (h : Mask f) (j : ℕ) (q : ℚ) :
    Measurable (fun p ↦ weighted U ω j f p q) := by
  have ht := A.translate_meas q j
  have hm : Measurable (crossNow U ω q j) := A.mtallyNow _ _
  exact ((mread measurable_fst (hm.comp measurable_snd.fst)).mul
    (Complex.continuous_conj.measurable.comp (mread measurable_fst
      (hm.comp measurable_snd.snd)))).mul
      (Complex.continuous_ofReal.measurable.comp (h.meas.comp
        ((ht.prodMap ht).comp measurable_snd)))

theorem weighted_bound (h : Mask f) (j : ℕ) {z : Book (n+2)} (hz : Tuned z)
    (p : Graph) (q : ℚ) : ‖weighted U ω j f (z,p) q‖ ≤ 1 := by
  simp only [weighted,norm_mul,RCLike.norm_conj,Complex.norm_real,hz.unit,one_mul,
    Real.norm_eq_abs]
  exact h.bound _

end Admitted
end PMix.Reversal.Atlas
