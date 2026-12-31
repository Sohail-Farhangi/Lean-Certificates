module

public import PMix.StripTint

/-! # The nonzero part of a finite mask is seated on the required floors -/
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


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


variable {A}
theorem Seated.tint {d : ℤ} (h : A.Seated j m I K r d p) (hp : p ∈ squareUnit)
    (hr : r ∈ levels (U.scaleAt ω j) α β) :
    readWeight U ω j m (tintNow U ω I K N α β j) p =
      shade N α β (U.rAt ω j K) (displacement (observe U ω j m p)) := by
  have hx := U.family.normalized ω
  have he := A.scale_pos j
  have h₁ := (U.stage ω j).scan_floor (p := p) hx he h.src h.left hp.2
  have h₂ := (U.stage ω j).scan_floor (p := toss (U.family.parameter ω) m p)
    hx he h.dst h.right hp.2
  have hl : sampleY (U.scaleAt ω j) ((U.stage ω j).scan p) ∈ Ico α β := by
    have hh : rankAt (U.scaleAt ω j) ((U.stage ω j).scan p) = r :=
      (U.stage ω j).scan_rank hx he h.src h.left hp.2
    rw [sampleY,hh]
    exact (levels_iff he).mp hr
  exact ite_eq_left (show _ ∧ _ ∧ _ from ⟨h₁.1,h₂.1,hl⟩)

variable (A)

theorem seat_tint (hp : p ∈ squareUnit)
    (hn : readWeight U ω j m (tintNow U ω I K N α β j) p ≠ 0) :
    ∃ r ∈ levels (U.scaleAt ω j) α β, ∃ d, A.Seated j m I K r d p := by
  let V := U.stage ω j
  let q := toss (U.family.parameter ω) m p
  let S := U.scaleAt ω j
  have hx := U.family.normalized ω
  simp only [readWeight,Function.comp_apply,tintNow,tinted,observe] at hn
  have act {P : Prop} [Decidable P] {a : ℝ} (ha : (if P then a else 0) ≠ 0) : P :=
    Classical.byContradiction fun he ↦ ha (ite_eq_right he)
  have he := act hn
  have hr := V.read_label hx (A.scale_pos j) hp he.1
  have hl := V.read_label hx (A.scale_pos j) (toss_into hx m hp) he.2.1
  let r := rankAt S (V.scan p)
  let l := rankAt S (V.scan q)
  refine ⟨r,(levels_iff (A.scale_pos j)).mpr he.2.2,(l:ℤ)-r,hr.1,by omega,?_,hr.2,?_⟩
  · rw [sub_add_cancel,Int.toNat_natCast]
    exact hl.1
  rw [sub_add_cancel,Int.toNat_natCast]
  exact hl.2

end Admitted
end PMix.Reversal.Atlas
