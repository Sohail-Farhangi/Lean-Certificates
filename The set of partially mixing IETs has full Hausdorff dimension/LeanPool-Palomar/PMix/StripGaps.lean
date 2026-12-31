module

public import PMix.StripSeat

/-! # Preservation of both chart differences within a strip -/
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


def displacement (z : Graph) : Plane := z.2 - z.1

variable {A}

theorem Seated.gaps (h : A.Seated j m I K r d p)
    (h' : A.Seated j m I K (a+r) d (toss (U.family.parameter ω) a p)) (hp : p ∈ squareUnit) :
    displacement (observe U ω j m (toss (U.family.parameter ω) a p)) =
      displacement (observe U ω j m p) := by
  have hx := U.family.normalized ω
  apply Prod.ext
  · have hr := (U.stage ω j).still_x (p := p) hx h.src h'.src h.left hp.2
    have hl : a+(d+r).toNat < A.chain.clock j K := by
      rw [show a+(d+r).toNat = (d+↑(a+r)).toNat by have := h.dst0; omega]
      exact h'.dst
    have ht := (U.stage ω j).still_x (p := toss (U.family.parameter ω) m p)
      hx h.dst hl h.right hp.2
    simp only [displacement,observe,Prod.fst_sub,toss_comm _ m a,hr,ht]
  apply mul_left_cancel₀ (A.scale_pos j).ne'
  exact (h'.diff (toss_into hx a hp)).trans (h.diff hp).symm

variable (A)

structure UniformStrip (j m : ℕ) (I K : Fin (n+2)) (R : Finset ℕ) (f : Graph → ℝ) :
    Prop where
  bounded : Mask f
  inside : ∀ r ∈ R, r < A.chain.clock j I
  support : ∀ p ∈ squareUnit, readWeight U ω j m f p ≠ 0 →
    ∃ r ∈ R, ∃ d, A.Seated j m I K r d p ∧
      ∀ l ∈ R, 0 ≤ d+l ∧ (d+l).toNat < A.chain.clock j K
  same : ∀ {p q r l d}, p ∈ squareUnit → q ∈ squareUnit → r ∈ R → l ∈ R →
    A.Seated j m I K r d p → A.Seated j m I K l d q →
    displacement (observe U ω j m p) = displacement (observe U ω j m q) →
    readWeight U ω j m f p = readWeight U ω j m f q

end Admitted
end PMix.Reversal.Atlas
