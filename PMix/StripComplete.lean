module

public import PMix.StripIdentity
public import PMix.StripMasks
public import PMix.StripSafe

/-! # Vanishing against all concrete strip tests -/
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


theorem tinted_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M)
    (ha : 0 ≤ α) (hb : α < β) (ht : β < u.val.1.2 I) (K : Fin (n+2)) (N : ℕ) :
    (∫ z, tintLimit u I K N α β z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
      ∂(L : Measure Picture)) = 0 := by
  have hh := A.both v.state (A.picture_limit v.law)
  refine A.strip_identity v (I := I) (K := K) (A.tint_masks v.high v.state hh I K N α β)
    ha hb ?_ he hr
  filter_upwards [A.strip_inside (α := α) ht v.state] with j hj using
    A.tint_uniform I K N (k j) hj

end Admitted
end PMix.Reversal.Atlas
