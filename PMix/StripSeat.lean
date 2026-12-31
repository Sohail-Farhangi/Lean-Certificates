module

public import PMix.LevelVanish
public import PMix.StampTrial

/-! # Matching the two old floor indices in an observed pair -/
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


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ}

structure Seated (j k : ℕ) (I K : Fin (n+2)) (r : ℕ) (d : ℤ) (p : Plane) : Prop where
  src : r < A.chain.clock j I
  dst0 : 0 ≤ d+r
  dst : (d+r).toNat < A.chain.clock j K
  left : p.1 ∈ (U.stage ω j).floorSet I r
  right : climb (U.family.parameter ω) k p.1 ∈ (U.stage ω j).floorSet K (d+r).toNat

variable {A}

theorem Seated.diff (h : A.Seated j m I K r d p) (hp : p ∈ squareUnit) :
    oldGap U ω j m p = d := by
  rw [A.oldGap_eq h.src h.dst h.left h.right hp.2]
  exact_mod_cast (show ((d+r).toNat:ℤ)-r = d by have := h.dst0; omega)

theorem Seated.unique (h : A.Seated j m I K r d p) (hl : l < A.chain.clock j I)
    (hm : p.1 ∈ (U.stage ω j).floorSet I l) : r = l :=
  (A.chain.parts.unique j I r I l h.src hl p.1 h.left hm).2

theorem Seated.above (h : A.Seated j m I K r d p)
    (hp : p ∈ squareUnit) (hs : a+r < A.chain.clock j I)
    (ht : (d+↑(a+r)).toNat < A.chain.clock j K) :
    A.Seated j m I K (a+r) d (toss (U.family.parameter ω) a p) := by
  have hx := U.family.normalized ω
  have h₁ := h.dst0
  refine ⟨hs,by omega,ht,((U.stage ω j).climb_floor_iff hx hp.1).mpr h.left,?_⟩
  have he : (d+↑(a+r)).toNat = a+(d+r).toNat := by omega
  rw [he]
  have hz := ((U.stage ω j).climb_floor_iff (m := a) hx (climb_into hx m hp.1)).mpr h.right
  change (toss _ m (toss _ a p)).1 ∈ _
  rw [toss_comm]
  exact hz

theorem Seated.below (h : A.Seated j m I K (a+r) d (toss (U.family.parameter ω) a p))
    (hp : p ∈ squareUnit) (hs : r < A.chain.clock j I)
    (ht : 0 ≤ d+r) (ht' : (d+r).toNat < A.chain.clock j K) :
    A.Seated j m I K r d p := by
  have hx := U.family.normalized ω
  refine ⟨hs,ht,ht',((U.stage ω j).climb_floor_iff hx hp.1).mp h.left,?_⟩
  have he : (d+↑(a+r)).toNat = a+(d+r).toNat := by omega
  apply ((U.stage ω j).climb_floor_iff (m := a) hx (climb_into hx m hp.1)).mp
  have hz := h.right
  change (toss (U.family.parameter ω) m (toss _ a p)).1 ∈ _ at hz
  rw [he,toss_comm] at hz
  exact hz

end Admitted
end PMix.Reversal.Atlas
