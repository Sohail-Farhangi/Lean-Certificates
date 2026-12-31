module

public import PMix.OffLaw

/-! # Recovering rectangle masses from off-diagonal tests -/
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


theorem integral_off {g : Plane → ℝ} (hm : Measurable g) :
    (∫ z, apartWeight z.1 * g z.2 ∂(L : Measure Picture)) =
      ∫ p, g p ∂offLaw L := by
  unfold offLaw
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator mapart]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1.1 ≠ z.1.2 <;> simp [apartWeight,Set.indicator,apart,hz]

theorem gap_off (he : MeasurableSet E) (hb : MeasurableSet B) (hb' : MeasurableSet B') :
    (∫ z, apartWeight z.1 * gapTest E B B' z.2 ∂(L : Measure Picture)) =
      (offLaw L).real (E ×ˢ B) - (offLaw L).real (E ×ˢ B') := by
  rw [integral_off (mgapTest he hb hb')]
  have hh : gapTest E B B' = fun p : Plane ↦
      (E ×ˢ B).indicator (fun _ ↦ (1:ℝ)) p -
      (E ×ˢ B').indicator (fun _ ↦ (1:ℝ)) p := by
    funext p
    by_cases h : p.1 ∈ E <;> simp [gapTest,flag,indicator,h]
  rw [hh,integral_sub ((integrable_const _).indicator (he.prod hb))
    ((integrable_const _).indicator (he.prod hb'))]
  exact congrArg₂ (· - ·) (integral_indicator_one (he.prod hb)) (integral_indicator_one (he.prod hb'))

end Admitted
end PMix.Reversal.Atlas
