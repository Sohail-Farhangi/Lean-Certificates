module

public import PMix.OffStationary
public import PMix.OffFactor

/-! # Invariance and exact normalization of the first off-diagonal marginal -/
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


theorem off_raw (L : ProbabilityMeasure Picture) (he : MeasurableSet E) :
    (offLaw L).map Prod.fst E =
      (L : Measure Picture) ((Prod.snd ⁻¹' (Prod.fst ⁻¹' E)) ∩ apart) := by
  unfold offLaw
  rw [Measure.map_apply measurable_fst he,
    Measure.map_apply measurable_snd (he.preimage measurable_fst),
    Measure.restrict_apply ((he.preimage measurable_fst).preimage measurable_snd)]

theorem off_preserves (v : A.SpectralView A.chain.channels u L b k π) :
    MeasurePreserving (exchange (evenOrder n) (U.family.parameter ω))
      ((offLaw L).map Prod.fst) ((offLaw L).map Prod.fst) := by
  have ht := (exchange_preserves (evenOrder n) (U.family.normalized ω)).measurable
  refine ⟨ht,?_⟩
  ext E he
  rw [Measure.map_apply ht he,off_raw L (he.preimage ht),off_raw L he]
  exact (A.old_invariant v).measure_preimage
    (((he.preimage measurable_fst).preimage measurable_snd).inter mapart).nullMeasurableSet

theorem off_uniform (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.fst = (L : Measure Picture) apart • μ := by
  obtain ⟨c,hc⟩ := A.chain.ergodic.eq_smul_of_absolutelyContinuous
    (A.off_preserves v) (A.off_fst v)
  have hm := off_raw L MeasurableSet.univ
  rw [hc] at hm
  simp only [preimage_univ,univ_inter,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one] at hm
  rw [hc,hm]

end Admitted
end PMix.Reversal.Atlas
