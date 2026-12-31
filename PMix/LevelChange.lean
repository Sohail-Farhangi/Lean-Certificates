module

public import PMix.MaskNow
public import PMix.DFT

/-! # The exact change of the level difference under a simultaneous shift -/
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


def gapY (p : Graph) := p.2.2-p.1.2
def levelDiff (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) (p : Graph) :=
  U.scaleAt ω j * gapY p

include A in
theorem unscale (j : ℕ) (c : Count (n+2)) :
    U.scaleAt ω j * coord (U.rAt ω j) c = coord (U.roofAt ω j) c := by
  change U.scaleAt ω j * (∑ i, c i • ((U.scaleAt ω j)⁻¹ * U.roofAt ω j i)) =
    ∑ i, c i • U.roofAt ω j i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_smul_comm,mul_inv_cancel_left₀ (A.scale_pos j).ne']

include A in
theorem level_change (j : ℕ) (r : ℝ) {p : Graph}
    (h₁ : p.1 ∈ domain (U.wAt ω j) (U.rAt ω j))
    (h₂ : p.2 ∈ domain (U.wAt ω j) (U.rAt ω j)) :
    levelDiff U ω j (march U ω r j p) = levelDiff U ω j p +
      (coord (U.roofAt ω j) (crossNow U ω r j p.1) -
       coord (U.roofAt ω j) (crossNow U ω r j p.2)) := by
  rw [← A.unscale,← A.unscale,crossNow,A.tallyNow_spec _ h₁,A.tallyNow_spec _ h₂]
  change U.scaleAt ω j * ((actualFlow U ω j (delay U ω r j) p.2).2 -
    (actualFlow U ω j (delay U ω r j) p.1).2) = _
  unfold levelDiff gapY
  ring

include A in
theorem phase_change (j : ℕ) (r : ℚ) (t : ℝ) {p : Graph}
    (h₁ : p.1 ∈ domain (U.wAt ω j) (U.rAt ω j))
    (h₂ : p.2 ∈ domain (U.wAt ω j) (U.rAt ω j)) :
    phase (t*levelDiff U ω j p) * weighted U ω j f (record (U.roofAt ω j) t,p) r =
    phase (t*levelDiff U ω j (march U ω r j p)) * f (march U ω r j p) := by
  simp only [weighted,record,A.level_change _ _ h₁ h₂,mul_add,mul_neg,sub_eq_add_neg,
    phase_add,Sampling.phase_conj,mul_assoc]

end Admitted
end PMix.Reversal.Atlas
