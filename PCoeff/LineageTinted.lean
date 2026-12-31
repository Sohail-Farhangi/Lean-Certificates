module

public import PCoeff.LineageMasks
public import PMix.StripOccupied
public import PMix.StripSafe
public import PMix.StripComplete

/-! # Validity of the weighted strip identity -/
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


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


variable {A}
theorem Seated.tint {d : ℤ} (h : A.Seated j m I K r d p) (hp : p ∈ squareUnit)
    (hr : r ∈ levels (U.scaleAt ω j) α β) :
    readWeight U ω j m (tintNow U ω I K N α β j) p =
      shade N α β (U.rAt ω j K) (displacement (observe U ω j m p)) := by
  have hx := U.normalized ω
  have he := A.scale_pos j
  have h₁ := (U.stage ω j).scan_floor (p := p) hx he h.src h.left hp.2
  have h₂ := (U.stage ω j).scan_floor (p := toss U.docket (U.parameter ω) m p)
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
  let q := toss U.docket (U.parameter ω) m p
  let S := U.scaleAt ω j
  have hx := U.normalized ω
  simp only [readWeight,Function.comp_apply,tintNow,tinted,observe] at hn
  have act {P : Prop} [Decidable P] {a : ℝ} (ha : (if P then a else 0) ≠ 0) : P :=
    Classical.byContradiction fun he ↦ ha (ite_eq_right he)
  have he := act hn
  have hr := V.read_label hx (A.scale_pos j) hp he.1
  have hl := V.read_label hx (A.scale_pos j) (toss_into (R₀:=U.docket) hx m hp) he.2.1
  let r := rankAt S (V.scan p)
  let l := rankAt S (V.scan q)
  refine ⟨r,(levels_iff (A.scale_pos j)).mpr he.2.2,(l:ℤ)-r,hr.1,by omega,?_,hr.2,?_⟩
  · rw [sub_add_cancel,Int.toNat_natCast]
    exact hl.1
  rw [sub_add_cancel,Int.toNat_natCast]
  exact hl.2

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


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


variable {A}

theorem Seated.valid_all {d : ℤ} (h : A.Seated j m I K r d p)
    (hp : p ∈ squareUnit) (hr : r ∈ levels (U.scaleAt ω j) α β)
    (hn : readWeight U ω j m (tintNow U ω I K N α β j) p ≠ 0) :
    ∀ l ∈ levels (U.scaleAt ω j) α β, 0 ≤ d+l ∧ (d+l).toNat < A.chain.clock j K := by
  rw [h.tint hp hr] at hn
  obtain ⟨_,h₀,h₁⟩ := shade_safe hn
  let S := U.scaleAt ω j
  let z := displacement (observe U ω j m p)
  have hs : 0 < S := A.scale_pos j
  have he : (d:ℝ)/S = z.2 := (div_eq_iff hs.ne').mpr (by
    rw [mul_comm]; exact (h.diff hp).symm)
  intro l hl
  obtain ⟨ha,hb⟩ := (levels_iff hs).mp hl
  have hq : (↑(d+(l:ℤ)):ℝ)/S = (l:ℝ)/S + z.2 := by
    rw [Int.cast_add,Int.cast_natCast,add_div,he,add_comm]
  have hlow : 0 ≤ (↑(d+(l:ℤ)):ℝ)/S := by
    rw [hq]
    exact h₀.le.trans (add_le_add_left ha _)
  have hpos : 0 ≤ d+(l:ℤ) := by
    have hp' : 0 ≤ (↑(d+(l:ℤ)):ℝ) := by
      simpa only [zero_mul] using (le_div_iff₀ hs).mp hlow
    exact_mod_cast hp'
  refine ⟨hpos,A.less_roof.mp ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hpos]
  exact hq.trans_lt ((add_lt_add_left hb _).trans h₁)

variable (A)

theorem tint_uniform (I K : Fin (n+2)) (N m : ℕ)
    (h : ∀ r ∈ levels (U.scaleAt ω j) α β, r < A.chain.clock j I) :
    A.UniformStrip j m I K (levels (U.scaleAt ω j) α β) (tintNow U ω I K N α β j) where
  bounded := tinted_mask U (msampleY _) _ _ _ _ _ _ _
  inside := h
  support p hp hn := by
    obtain ⟨r,hr,d,hc⟩ := A.seat_tint hp hn
    exact ⟨r,hr,d,hc,hc.valid_all hp hr hn⟩
  same hp hq hr hl hc hd he := by rw [hc.tint hp hr,hd.tint hq hl,he]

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

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}


theorem tinted_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M)
    (ha : 0 ≤ α) (hb : α < β) (ht : β < u.val.1.2 I) (K : Fin (n+2)) (N : ℕ) :
    (∫ z, tintLimit u I K N α β z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
      ∂(L : Measure Picture)) = 0 := by
  have hh := A.both v.state (A.picture_limit v.law)
  refine A.strip_identity v (I := I) (K := K) (A.tint_masks v.high v.state hh I K N α β)
    ha hb ?_ he hr
  filter_upwards [A.strip_inside (α := α) ht v.state] with j hj using
    A.tint_uniform I K N (k j) hj

end Admitted
end PMix.Lineage.Atlas
end
