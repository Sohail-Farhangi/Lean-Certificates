module

public import PMix.StripIntegrals

/-! # Averaging a weighted test over a whole strip -/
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


include h

theorem portion_sum (g : ℕ → ℤ → ℝ) (G : Plane → ℝ)
    (he : ∀ p ∈ squareUnit, ∀ r ∈ R, ∀ d, A.Seated j m I K r d p → G p = g r d) :
    (∫ p, readWeight U ω j m f p * G p ∂μ.prod μ) =
      ∫ p, ∑ r ∈ R, portion U ω j m I f (g r) r p ∂μ.prod μ := by
  apply integral_congr_ae
  filter_upwards [square_full] with p hp
  by_cases hz : readWeight U ω j m f p = 0
  · simp [portion,hz]
  obtain ⟨r,hr,d,hc,_⟩ := h.support p hp hz
  rw [Finset.sum_eq_single_of_mem r hr,portion,ite_eq_left hc.left,
    he p hp r hr d hc,hc.diff hp,Int.floor_intCast]
  intro l hl hne
  have hh : p.1 ∉ (U.stage ω j).floorSet I l := fun hm ↦ hne (hc.unique (h.inside _ hl) hm).symm
  rw [portion,ite_eq_right hh]

theorem portion_identity (hr : r ∈ R) (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) :
    (∫ p, bill U ω j m f g p ∂μ.prod μ) =
      (R.card:ℝ) * ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  have he := h.portion_sum (fun _ ↦ g) (fun p ↦ g ⌊oldGap U ω j m p⌋)
    (fun p hp _ _ d hc ↦ by rw [hc.diff hp,Int.floor_intCast])
  refine he.trans ?_
  rw [integral_finsetSum _ (fun i hi ↦ h.int_portion g hg hi)]
  exact (Finset.sum_congr rfl (fun i hi ↦ h.int_same hr hi g)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul])

theorem average (g : ℕ → ℤ → ℝ) (hg : ∀ r d, |g r d| ≤ 1)
    (G : Plane → ℝ)
    (he : ∀ p ∈ squareUnit, ∀ r ∈ R, ∀ d, A.Seated j m I K r d p → G p = g r d) :
    (∫ p, readWeight U ω j m f p * (∑ r ∈ R, g r ⌊oldGap U ω j m p⌋) ∂μ.prod μ) =
      (R.card:ℝ) * ∫ p, readWeight U ω j m f p * G p ∂μ.prod μ := by
  rw [h.portion_sum g G he,integral_finsetSum _ (fun i hi ↦ h.int_portion _ (hg i) hi),
    Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  change (∫ p, ∑ i ∈ R, bill U ω j m f (g i) p ∂μ.prod μ) = _
  rw [integral_finsetSum _ (fun i _ ↦ h.int_bill _ (hg i))]
  exact Finset.sum_congr rfl fun i hi ↦ h.portion_identity hi _ (hg i)

end UniformStrip
end Admitted
end PMix.Reversal.Atlas
