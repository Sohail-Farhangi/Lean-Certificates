module

public import PCoeff.LineageViews
public import PCoeff.LineageTrials
public import PCoeff.LineageAlphabet
public import PMix.LevelVanish
public import PMix.StripSeat
public import PMix.StripGaps
public import PMix.StripShift

/-! # Vanishing energy and displacement on occupied strips -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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


theorem vanish_energy (v : A.SpectralView A.chain.channels u L b k π)
    (h : Masks (L.map Prod.fst) b F f) {m a : ℕ} (ha : a < A.chain.clock m I) :
    Tendsto (fun j ↦ energy U ω (b j) (k j) (F (b j)) ((U.stage ω m).floorSet I a))
      atTop (𝓝 0) := by
  have hj := A.picture_limit v.law
  have ht := A.chain.channels_limit (g := fun j t ↦ ‖oscill U ω (b j) (k j) (F (b j)) t‖) ha
    (fun i ↦ A.ripple_zero h v.high v.state hj (v.phases i) (v.alone i))
  have he := ht.const_mul 4
  rw [mul_zero] at he
  exact he

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
  right : climb U.docket (U.parameter ω) k p.1 ∈ (U.stage ω j).floorSet K (d+r).toNat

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
    A.Seated j m I K (a+r) d (toss U.docket (U.parameter ω) a p) := by
  have hx := U.normalized ω
  have h₁ := h.dst0
  refine ⟨hs,by omega,ht,((U.stage ω j).climb_floor_iff hx hp.1).mpr h.left,?_⟩
  have he : (d+↑(a+r)).toNat = a+(d+r).toNat := by omega
  rw [he]
  have hz := ((U.stage ω j).climb_floor_iff (m := a) hx (climb_into (R₀:=U.docket) hx m hp.1)).mpr h.right
  change (toss U.docket _ m (toss U.docket _ a p)).1 ∈ _
  rw [toss_comm]
  exact hz

theorem Seated.below (h : A.Seated j m I K (a+r) d (toss U.docket (U.parameter ω) a p))
    (hp : p ∈ squareUnit) (hs : r < A.chain.clock j I)
    (ht : 0 ≤ d+r) (ht' : (d+r).toNat < A.chain.clock j K) :
    A.Seated j m I K r d p := by
  have hx := U.normalized ω
  refine ⟨hs,ht,ht',((U.stage ω j).climb_floor_iff hx hp.1).mp h.left,?_⟩
  have he : (d+↑(a+r)).toNat = a+(d+r).toNat := by omega
  apply ((U.stage ω j).climb_floor_iff (m := a) hx (climb_into (R₀:=U.docket) hx m hp.1)).mp
  have hz := h.right
  change (toss U.docket (U.parameter ω) m (toss U.docket _ a p)).1 ∈ _ at hz
  rw [he,toss_comm] at hz
  exact hz

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
    (h' : A.Seated j m I K (a+r) d (toss U.docket (U.parameter ω) a p)) (hp : p ∈ squareUnit) :
    displacement (observe U ω j m (toss U.docket (U.parameter ω) a p)) =
      displacement (observe U ω j m p) := by
  have hx := U.normalized ω
  apply Prod.ext
  · have hr := (U.stage ω j).still_x (p := p) hx h.src h'.src h.left hp.2
    have hl : a+(d+r).toNat < A.chain.clock j K := by
      rw [show a+(d+r).toNat = (d+↑(a+r)).toNat by have := h.dst0; omega]
      exact h'.dst
    have ht := (U.stage ω j).still_x (p := toss U.docket (U.parameter ω) m p)
      hx h.dst hl h.right hp.2
    simp only [displacement,observe,Prod.fst_sub,toss_comm U _ m a,hr,ht]
  apply mul_left_cancel₀ (A.scale_pos j).ne'
  exact (h'.diff (toss_into (R₀:=U.docket) hx a hp)).trans (h.diff hp).symm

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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


def portion (U : Atlas n) (ω : ℕ → Fin U.m) (j m : ℕ) (I : Fin (n+2))
    (f : Graph → ℝ) (g : ℤ → ℝ) (r : ℕ) (p : Plane) :=
  if p.1 ∈ (U.stage ω j).floorSet I r then
    readWeight U ω j m f p * g ⌊oldGap U ω j m p⌋ else 0

include h

theorem aligned (hr : r ∈ R) (hl : a+r ∈ R) (hp : p ∈ squareUnit)
    (g : ℤ → ℝ) (hc : A.Seated j m I K r d p)
    (hc' : A.Seated j m I K (a+r) d (toss U.docket (U.parameter ω) a p)) :
    portion U ω j m I f g (a+r) (toss U.docket (U.parameter ω) a p) =
    portion U ω j m I f g r p := by
  have hp' := toss_into (R₀:=U.docket) (U.normalized ω) a hp
  have he := hc.gaps hc' hp
  rw [portion,portion,ite_eq_left hc'.left,ite_eq_left hc.left,
    h.same hp' hp hl hr hc' hc he,hc'.diff hp',hc.diff hp]

theorem portion_up (hr : r ∈ R) (hl : a+r ∈ R) (hp : p ∈ squareUnit)
    (g : ℤ → ℝ) :
    portion U ω j m I f g (a+r) (toss U.docket (U.parameter ω) a p) =
    portion U ω j m I f g r p := by
  have hx := U.normalized ω
  have hp' := toss_into (R₀:=U.docket) hx a hp
  have ht : (toss U.docket (U.parameter ω) a p).1 ∈ (U.stage ω j).floorSet I (a+r) ↔
      p.1 ∈ (U.stage ω j).floorSet I r :=
    (U.stage ω j).climb_floor_iff hx hp.1
  by_cases hh : p.1 ∈ (U.stage ω j).floorSet I r
  · by_cases he : readWeight U ω j m f p = 0
    · by_cases he' : readWeight U ω j m f (toss U.docket (U.parameter ω) a p) = 0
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
end PMix.Lineage.Atlas
end
