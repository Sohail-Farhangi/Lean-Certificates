module

public import PMix.StripMean
public import PMix.StripBit
public import PMix.StripArea

/-! # Identifying the source and target event on every occupied floor -/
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


variable {B : Set ℝ} {M : Fin (n+2)} {a' : ℕ}

def gapTest (E B B' : Set ℝ) (p : Plane) :=
  flag E p.1 * (flag B p.2 - flag B' p.2)

def checkOld (U : Atlas n) (ω : ℕ → Fin U.L.m) (m : ℕ)
    (E B B' : Set ℝ) (p : Plane) :=
  gapTest E B B' (p.1,climb (U.family.parameter ω) m p.1)

variable {A}

theorem Seated.check (h : A.Seated j m I K r d p)
    (he : (A.chain.level j).Names (flag E)) (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p =
    A.chain.trial E s M a j I K d r := by
  have h₁ := A.chain.later_names hs (A.chain.start_name (Nat.lt_of_succ_lt ha))
  have h₂ := A.chain.later_names hs (A.chain.start_name ha)
  rw [Chain.trial,Chain.contrast,A.chain.bit_eq he h.src h.left,
    A.chain.bit_eq h₁ h.dst h.right,A.chain.bit_eq h₂ h.dst h.right]
  rfl

theorem UniformStrip.mean_old (h : A.UniformStrip j m I K R f)
    (he : (A.chain.level j).Names (flag E)) (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    (∫ p, readWeight U ω j m f p *
      (∑ r ∈ R, A.chain.trial E s M a j I K ⌊oldGap U ω j m p⌋ r) ∂μ.prod μ) =
       (R.card:ℝ) * ∫ p, readWeight U ω j m f p *
        checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p
          ∂μ.prod μ :=
  h.average (fun r d ↦ A.chain.trial E s M a j I K d r)
    (fun _ _ ↦ A.chain.trial_bound _ _ _ _ _ _ _ _ _) _
    (fun _ _ _ _ _ hc ↦ hc.check he hs ha)

end Admitted
end PMix.Reversal.Atlas
