module

public import PMix.StripGaps

/-! # Equality of one-floor tests under a simultaneous translation -/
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

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


def portion (U : Atlas n) (ω : ℕ → Fin U.L.m) (j m : ℕ) (I : Fin (n+2))
    (f : Graph → ℝ) (g : ℤ → ℝ) (r : ℕ) (p : Plane) :=
  if p.1 ∈ (U.stage ω j).floorSet I r then
    readWeight U ω j m f p * g ⌊oldGap U ω j m p⌋ else 0

include h

theorem aligned (hr : r ∈ R) (hl : a+r ∈ R) (hp : p ∈ squareUnit)
    (g : ℤ → ℝ) (hc : A.Seated j m I K r d p)
    (hc' : A.Seated j m I K (a+r) d (toss (U.family.parameter ω) a p)) :
    portion U ω j m I f g (a+r) (toss (U.family.parameter ω) a p) =
    portion U ω j m I f g r p := by
  have hp' := toss_into (U.family.normalized ω) a hp
  have he := hc.gaps hc' hp
  rw [portion,portion,ite_eq_left hc'.left,ite_eq_left hc.left,
    h.same hp' hp hl hr hc' hc he,hc'.diff hp',hc.diff hp]

theorem portion_up (hr : r ∈ R) (hl : a+r ∈ R) (hp : p ∈ squareUnit)
    (g : ℤ → ℝ) :
    portion U ω j m I f g (a+r) (toss (U.family.parameter ω) a p) =
    portion U ω j m I f g r p := by
  have hx := U.family.normalized ω
  have hp' := toss_into hx a hp
  have ht : (toss (U.family.parameter ω) a p).1 ∈ (U.stage ω j).floorSet I (a+r) ↔
      p.1 ∈ (U.stage ω j).floorSet I r :=
    (U.stage ω j).climb_floor_iff hx hp.1
  by_cases hh : p.1 ∈ (U.stage ω j).floorSet I r
  · by_cases he : readWeight U ω j m f p = 0
    · by_cases he' : readWeight U ω j m f (toss (U.family.parameter ω) a p) = 0
      · simp [portion,he,he']
      obtain ⟨l,_,d,hc,hf⟩ := h.support _ hp' he'
      have hq := hc.unique (h.inside _ hl) (ht.mpr hh)
      subst l
      exact h.aligned hr hl hp g (hc.below hp (h.inside _ hr) (hf _ hr).1 (hf _ hr).2) hc
    obtain ⟨l,_,d,hc,hf⟩ := h.support _ hp he
    have hq := hc.unique (h.inside _ hr) hh
    subst l
    exact h.aligned hr hl hp g hc (hc.above hp (h.inside _ hl) (hf _ hl).2)
  rw [portion,portion,ite_eq_right (mt ht.mp hh),ite_eq_right hh]

end UniformStrip
end Admitted
end PMix.Reversal.Atlas
