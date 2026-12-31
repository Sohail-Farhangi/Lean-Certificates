module

public import PMix.ScreenLimit

/-! # The two marginals of the restriction away from the diagonal -/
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


def offLaw (L : ProbabilityMeasure Picture) : Measure Plane :=
  ((L : Measure Picture).restrict apart).map Prod.snd

instance : IsFiniteMeasure (offLaw L) := by unfold offLaw; infer_instance

theorem off_le (L : ProbabilityMeasure Picture) :
    offLaw L ≤ (L.map Prod.snd : Measure Plane) :=
  Measure.map_mono Measure.restrict_le_self measurable_snd

theorem off_fst (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.fst ≪ μ := by
  have he : (L.map Prod.snd : Measure Plane).map Prod.fst = μ :=
    congrArg ProbabilityMeasure.toMeasure (A.old_marginals v).1
  exact ((Measure.map_mono (off_le L) measurable_fst).trans_eq he).absolutelyContinuous

theorem off_snd (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.snd ≪ μ := by
  have he : (L.map Prod.snd : Measure Plane).map Prod.snd = μ :=
    congrArg ProbabilityMeasure.toMeasure (A.old_marginals v).2
  exact ((Measure.map_mono (off_le L) measurable_snd).trans_eq he).absolutelyContinuous

end Admitted
end PMix.Reversal.Atlas
