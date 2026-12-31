module

public import PMix.StripShift

/-! # Integrability of floor tests and equality of their laws -/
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


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


def bill (U : Atlas n) (ω : ℕ → Fin U.L.m) (j m : ℕ)
    (f : Graph → ℝ) (g : ℤ → ℝ) (p : Plane) :=
  readWeight U ω j m f p * g ⌊oldGap U ω j m p⌋

include h

theorem mbill (g : ℤ → ℝ) : Measurable (bill U ω j m f g) :=
  (h.bounded.meas.comp (A.obs_mp j m).measurable).mul
    ((measurable_of_countable g).comp (A.oldGap_meas j m).floor)

theorem int_bill (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) :
    Integrable (bill U ω j m f g) (μ.prod μ) := by
  refine Integrable.of_bound (h.mbill g).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [bill,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (h.bounded.bound _)

theorem mportion (g : ℤ → ℝ) (hr : r ∈ R) : Measurable (portion U ω j m I f g r) :=
  Measurable.ite (((U.stage ω j).floor_meas (h.inside _ hr)).preimage measurable_fst)
    (h.mbill g) measurable_const

theorem int_portion (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) (hr : r ∈ R) :
    Integrable (portion U ω j m I f g r) (μ.prod μ) := by
  refine (h.int_bill g hg).mono (h.mportion g hr).aestronglyMeasurable ?_
  refine .of_forall fun p ↦ ?_
  unfold portion
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem int_up (hr : r ∈ R) (hl : a+r ∈ R) (g : ℤ → ℝ) :
    (∫ p, portion U ω j m I f g (a+r) p ∂μ.prod μ) =
      ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  have ht := toss_mp (U.family.normalized ω) a
  conv_lhs => rw [← ht.map_eq,integral_map ht.measurable.aemeasurable
    (h.mportion g hl).aestronglyMeasurable]
  exact integral_congr_ae (square_full.mono fun _ hp ↦ h.portion_up hr hl hp g)

theorem int_same (hr : r ∈ R) (hl : l ∈ R) (g : ℤ → ℝ) :
    (∫ p, portion U ω j m I f g l p ∂μ.prod μ) =
      ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  rcases le_total r l with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' he
    exact h.int_up hr hl g
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' he
  exact (h.int_up hl hr g).symm

end UniformStrip
end Admitted
end PMix.Reversal.Atlas
