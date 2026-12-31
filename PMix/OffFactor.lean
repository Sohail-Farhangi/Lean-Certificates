module

public import PMix.OffIntegral
public import PMix.LawProduct

/-! # The off-diagonal law factors over the first marginal -/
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

open Depth Screen


theorem off_rect (v : A.SpectralView A.chain.channels u L b k π) :
    A.chain.RectBalance (offLaw L) := by
  intro q I a ha s J r hr
  have h := apart_zero A v ha hr
  rw [gap_off ((U.stage ω q).floor_meas ha)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr))
    ((U.stage ω s).floor_meas hr),sub_eq_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem off_factor (v : A.SpectralView A.chain.channels u L b k π) :
    offLaw L = ((offLaw L).map Prod.fst).prod μ :=
  A.chain.factorization (A.off_fst v) (A.off_snd v) (A.off_rect v)

end Admitted
end PMix.Reversal.Atlas
