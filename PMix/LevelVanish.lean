module

public import PMix.LevelBound
public import PMix.TheoremViews

/-! # Decay of the old-floor spectral bound on every selected view -/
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


theorem vanish_energy (v : A.SpectralView A.chain.channels u L b k π)
    (h : Masks (L.map Prod.fst) b F f) {m a : ℕ} (ha : a < A.chain.clock m I) :
    Tendsto (fun j ↦ energy U ω (b j) (k j) (F (b j)) ((U.stage ω m).floorSet I a))
      atTop (𝓝 0) := by
  have hj := A.picture_limit v.law
  have ht := A.chain.channels_limit (g := fun j t ↦ ‖oscill U ω (b j) (k j) (F (b j)) t‖) ha
    (fun i ↦ A.ripple_zero h v.high v.state hj (v.phases i) (v.alone i))
  have he := ht.const_mul 4
  rw [mul_zero] at he
  exact he

end Admitted
end PMix.Reversal.Atlas
