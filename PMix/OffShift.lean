module

public import PMix.OffLaw
public import PMix.ProbeBreak
public import PMix.SeenMarch

/-! # Simultaneous shift by one at a finite observation scale -/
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


def oldShift (U : Atlas n) (ω : ℕ → Fin U.L.m) :=
  Prod.map (exchange (evenOrder n) (U.family.parameter ω))
    (exchange (evenOrder n) (U.family.parameter ω))

def geomShift (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) :=
  Prod.map (actualFlow U ω j 1) (actualFlow U ω j 1)

def shiftAt (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) :=
  Prod.map (geomShift U ω j) (oldShift U ω)

include A in
theorem unit_scan (j : ℕ) (hp : p ∈ squareUnit) :
    actualFlow U ω j 1 ((U.stage ω j).scan p) =
      (U.stage ω j).scan (toss (U.family.parameter ω) 1 p) := by
  unfold actualFlow scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp]

include A in
theorem unit_record (j k : ℕ) :
    shiftAt U ω j ∘ recordAt U ω j k =ᵐ[μ.prod μ]
      recordAt U ω j k ∘ toss (U.family.parameter ω) 1 := by
  filter_upwards [square_full,(toss_mp (U.family.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  apply Prod.ext
  · simp only [Function.comp_apply,shiftAt,geomShift,recordAt,observe,Prod.map_apply,
      A.unit_scan _ hp,A.unit_scan _ hk,toss_comm (U.family.parameter ω) k 1]
  exact Prod.ext rfl (congrArg Prod.fst (toss_comm (U.family.parameter ω) 1 k p))

theorem old_mshift (U : Atlas n) (ω : ℕ → Fin U.L.m) : Measurable (oldShift U ω) := by
  have h := (exchange_preserves (evenOrder n) (U.family.normalized ω)).measurable
  exact h.prodMap h

include A in
theorem unit_preserves (j k : ℕ) :
    MeasurePreserving (shiftAt U ω j) (recordLaw U ω j k) (recordLaw U ω j k) := by
  have hm := A.mactualFlow j 1
  have hf : Measurable (shiftAt U ω j) := (hm.prodMap hm).prodMap (old_mshift U ω)
  have ho := A.record_mp j k
  have ht := toss_mp (U.family.normalized ω) 1
  refine ⟨hf,?_⟩
  conv_lhs => rw [← ho.map_eq,Measure.map_map hf ho.measurable,
    Measure.map_congr (A.unit_record j k)]
  exact (ho.comp ht).map_eq

end Admitted
end PMix.Reversal.Atlas
