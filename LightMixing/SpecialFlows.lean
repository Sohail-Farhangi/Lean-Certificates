module

public import LightMixing.KeaneParameters
public import LightMixing.LinearRoof
public import LightMixing.MildExample
public import LightMixing.Suspensions
public import LightMixing.ThreeIntervals
public import Mixing.FMZRepresentations

@[expose] public section

/-! ## LightMixing.ExamplesStepVisits -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace StepFlow
open LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

/-- Integer visits to a half-open interval. -/
def visits (a b : ℝ) (q : ℕ) (x : T) : ℤ :=
  ∑ i ∈ Finset.range q, if rep ((rot a)^[i] x) < b then 1 else 0

theorem visits_bound {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (r : Approx a) (x : T) :
    |(visits a b r.q x : ℝ) - r.q * b| ≤ 5 := by
  have h := r.before_bound (rep x) hb.1 hb.2
  simpa only [visits,rot_iterate,rep_add,phase,before,Int.cast_sum,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero] using! h

variable {J : Type*} [Fintype J]

/-- Finite step roofs in the basis of half-open initial intervals.
Differences give arbitrary half-open intervals. Both the lengths and
the coefficients may be irrational. -/
def steps (b h : J → ℝ) (x : T) :=
  ∑ i, h i * (if rep x < b i then 1 else 0 : ℝ)

theorem sum_steps (a : ℝ) (b h : J → ℝ) (q : ℕ) (x : T) :
    totalRoof (rot a) (steps b h) q x = ∑ i, h i * (visits a (b i) q x : ℝ) := by
  simp only [totalRoof,steps,visits,Int.cast_sum,apply_ite Int.cast,Int.cast_one,
    Int.cast_zero,Finset.mul_sum]
  exact Finset.sum_comm

theorem steps_bound (b h : J → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (r : Approx a) (x : T) :
    |totalRoof (rot a) (steps b h) r.q x - r.q * ∑ i, h i * b i| ≤ ∑ i, |h i| * 5 := by
  rw [sum_steps,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [mul_left_comm (r.q : ℝ) (h i),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (visits_bound (hb i) r x) (abs_nonneg _)

abbrev offsets := ↥(Finset.Icc (-6 : ℤ) 6)

theorem visits_offset {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (r : Approx a) (x : T) :
    ∃ i : offsets, ⌊(r.q:ℝ)*b⌋ + i.val = visits a b r.q x := by
  let d := visits a b r.q x - ⌊(r.q:ℝ)*b⌋
  have hd : d ∈ Finset.Icc (-6 : ℤ) 6 := by
    have h := abs_le.mp (visits_bound hb r x)
    have hi := Int.floor_le ((r.q:ℝ)*b)
    have hj := Int.lt_floor_add_one ((r.q:ℝ)*b)
    have he : (-6:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ 6 := by
      dsimp [d]
      rw [Int.cast_sub]
      constructor <;> linarith
    exact Finset.mem_Icc.mpr (by exact_mod_cast he)
  exact ⟨⟨d,hd⟩,add_sub_cancel _ _⟩

theorem steps_finite (b h : J → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (r : ℕ → Approx a) :
    FiniteValues volume (fun j ↦ totalRoof (rot a) (steps b h) (r j).q) := by
  classical
  let e := Fintype.equivFin (J → offsets)
  refine ⟨_,fun j p ↦ ∑ i, h i * ((⌊((r j).q:ℝ)*b i⌋ + (e.symm p i).val : ℤ) : ℝ),?_⟩
  intro j
  refine Eventually.of_forall fun x ↦ ?_
  choose u hu using fun i ↦ visits_offset (hb i) (r j) x
  refine ⟨e u,?_⟩
  simp only [e.symm_apply_apply,hu,sum_steps]

end StepFlow
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesStepFlow -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace StepFlow
open LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable [StandardBorelSpace X] {f : T → ℝ} {J : Type*} [Fintype J]

theorem totalRoof_congr {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {g : Y → Y} (hg : MeasurePreserving g μ μ) {v w : Y → ℝ} (he : v =ᵐ[μ] w) (q : ℕ) :
    totalRoof g v q =ᵐ[μ] totalRoof g w q := by
  have hp : ∀ᵐ x ∂μ, ∀ i : ℕ, v (g^[i] x) = w (g^[i] x) :=
    ae_all_iff.mpr fun i ↦ (hg.iterate i).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [hp] with x hx
  exact Finset.sum_congr rfl fun i _ ↦ hx i

/-- The step-roof corollary of Proposition 5.12, allowing arbitrary
real heights and modification of the roof on a null set. -/
theorem step_flow (S : Suspension R volume (rot a) f) (ha : Irrational a)
    (b h : J → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hf : f =ᵐ[volume] steps b h)
    {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      ∃ p ∈ freeUltrafilters (Multiplicative ℤ), FiniteTimeLimit R t p := by
  obtain ⟨r,hr⟩ := good_returns ha
  have he (j : ℕ) : totalRoof (rot a) f (r j).q =ᵐ[volume]
      totalRoof (rot a) (steps b h) (r j).q := by
    have hm : MeasurePreserving (rot a) volume volume := rot_preserving (a:T)
    exact totalRoof_congr hm hf _
  have hd : BoundedDeviation volume (rot a) f (fun j ↦ (r j).q) (∑ i, h i * b i) := by
    refine ⟨∑ i, |h i| * 5,fun j ↦ ?_⟩
    filter_upwards [he j] with x hx
    rw [hx]
    exact steps_bound b h hb (r j) x
  have hfin : FiniteValues volume (fun j ↦ totalRoof (rot a) f (r j).q) := by
    obtain ⟨k,v,hv⟩ := steps_finite b h hb r
    refine ⟨k,v,fun j ↦ ?_⟩
    filter_upwards [he j,hv j] with x hx hx'
    rwa [hx]
  let := circle_infinite ha
  obtain ⟨p,hp,hg,_,hl⟩ := proposition5_12 S (rot_ergodic ha) hr (return_tendsto r hr) hd ht
  exact ⟨hg,p,hp,hl hfin⟩

def threeStep (a : ℝ) (x : T) : ℝ :=
  1 + Real.sqrt 2 * (if rep x < 1/2 then 1 else 0) +
    Real.sqrt 3 * (if rep x < 1-a then 1 else 0)

theorem three_step_flow (S : Suspension R volume (rot a) (threeStep a)) (ha : Irrational a)
    (ha' : a ∈ Icc 0 1) {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      ∃ p ∈ freeUltrafilters (Multiplicative ℤ), FiniteTimeLimit R t p := by
  let b : Option Bool → ℝ
    | none => 1
    | some false => 1/2
    | some true => 1-a
  let h : Option Bool → ℝ
    | none => 1
    | some false => Real.sqrt 2
    | some true => Real.sqrt 3
  refine step_flow S ha b h ?_ ?_ ht
  · rintro (_|(_|_))
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨by norm_num [b],by norm_num [b]⟩
    · simp only [b,mem_Icc]
      constructor <;> linarith [ha'.1,ha'.2]
  · refine Eventually.of_forall fun x ↦ ?_
    simp only [threeStep,steps,Fintype.sum_option,Fintype.sum_bool,b,h,(rep_mem x).2,↓reduceIte,one_mul]
    ring

end StepFlow
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesGoldenField -/

section
noncomputable section
namespace LightMixing.Flow.Golden
open Real

theorem notSquare (n k : ℕ) (h₁ : k*k < n) (h₂ : n < (k+1)*(k+1)) : ¬ IsSquare n := by
  rintro ⟨u,rfl⟩
  rcases le_or_gt u k with h|h
  · exact h₁.not_ge (Nat.mul_le_mul h h)
  · exact h₂.not_ge (Nat.mul_le_mul h h)

theorem irrFive : Irrational (√5) := by
  simpa using (irrational_sqrt_natCast_iff (n := 5)).mpr (notSquare 5 2 (by decide) (by decide))

theorem coeff_zero {a b : ℚ} (h : (a:ℝ) + b*√5 = 0) : b = 0 := by
  by_contra hb
  apply irrFive
  refine ⟨-a / b,?_⟩
  push_cast
  apply (div_eq_iff (Rat.cast_ne_zero.mpr hb)).mpr
  linarith

theorem sqFive : √5^2 = 5 := sq_sqrt (by norm_num)

/-- The field of real numbers expressible as a rational linear
combination of one and the square root of five. -/
def K : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √5}
  zero_mem' := ⟨0,0,by norm_num⟩
  one_mem' := ⟨1,0,by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c+5*b*d,b*c+a*d,?_⟩
    push_cast
    linear_combination (b:ℝ) * d * sqFive
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    by_cases h : (a:ℝ)+b*√5 = 0
    · exact ⟨0,0,by simp [h]⟩
    have hc : (a:ℝ) - b*√5 ≠ 0 := by
      intro he
      have hb : -b = 0 := coeff_zero (a := a) (by push_cast; linarith)
      simp only [neg_eq_zero] at hb
      apply h
      simpa [hb] using he
    have hd : (a:ℝ)^2 - 5*b^2 ≠ 0 := by
      convert mul_ne_zero h hc using 1
      linear_combination (b:ℝ)^2 * sqFive
    refine ⟨a/(a^2-5*b^2),-b/(a^2-5*b^2),?_⟩
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, neg_mul, ← sub_eq_add_neg]
    apply (eq_div_iff hd).mpr
    rw [inv_mul_eq_div]
    exact (div_eq_iff h).mpr (by linear_combination (b:ℝ)^2 * sqFive)

theorem field_eq : Subfield.closure {√5} = K := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro _ rfl
    exact ⟨0,1,by norm_num⟩
  · rintro _ ⟨a,b,rfl⟩
    let L : Subfield ℝ := Subfield.closure {√5}
    have hq (q : ℚ) : (q:ℝ) ∈ L := by
      rw [Rat.cast_def]
      exact L.div_mem (L.intCast_mem _) (by exact_mod_cast L.intCast_mem (q.den:ℤ))
    exact L.add_mem (hq _) (L.mul_mem (hq _) (Subfield.subset_closure (Set.mem_singleton _)))

end LightMixing.Flow.Golden
end
end

/-! ## LightMixing.ExamplesGoldenRoots -/

section
noncomputable section
namespace LightMixing.Flow.Golden
open Real


theorem excludes (d : ℕ) (h : ¬ IsSquare d) (h' : ¬ IsSquare (5*d)) : √(d:ℝ) ∉ K := by
  rintro ⟨a,b,he⟩
  have hs := sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  rw [he] at hs
  have hzero : 2*a*b = 0 := by
    apply coeff_zero (a := a^2 + 5*b^2 - d)
    push_cast
    linear_combination hs - (b:ℝ)^2 * sqFive
  rcases mul_eq_zero.mp hzero with ha|hb
  · have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    apply irrational_sqrt_natCast_iff.mpr h'
    refine ⟨|5*b|,?_⟩
    push_cast
    rw [← sqrt_sq_eq_abs]
    congr 1
    simp only [ha',Rat.cast_zero,zero_add] at hs
    linear_combination 5 * hs - 5 * (b:ℝ)^2 * sqFive
  · apply irrational_sqrt_natCast_iff.mpr h
    exact ⟨a,by simpa [hb] using he.symm⟩

theorem excludes2 : √2 ∉ K := by
  simpa using excludes 2 (notSquare 2 1 (by decide) (by decide))
    (notSquare (5*2) 3 (by decide) (by decide))

theorem excludes3 : √3 ∉ K := by
  simpa using excludes 3 (notSquare 3 1 (by decide) (by decide))
    (notSquare (5*3) 3 (by decide) (by decide))

theorem excludes6 : √6 ∉ K := by
  simpa using excludes 6 (notSquare 6 2 (by decide) (by decide))
    (notSquare (5*6) 5 (by decide) (by decide))

end LightMixing.Flow.Golden
end
end

/-! ## LightMixing.ExamplesGoldenIndependence -/

section
noncomputable section
namespace LightMixing.Flow.Golden
open Real


theorem coefficient_independence {a b c : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h : a + b * √2 + c * √3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hb' : b = 0 := by
    by_contra hn
    by_cases h0 : c = 0
    · apply excludes2
      rw [show √2 = (-a)/b from (eq_div_iff hn).mpr (by rw [h0] at h; linarith)]
      exact K.div_mem (K.neg_mem ha) hb
    have hmul : √2 * √3 = √6 := by
      rw [← Real.sqrt_mul (by norm_num),show (2:ℝ)*3 = 6 by norm_num]
    have he : √6 = (a^2 - 2*b^2 - 3*c^2)/(2*b*c) := by
      apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) hn) h0)).mpr
      have hsq : a^2 = (b*√2+c*√3)^2 := by
        rw [show a = -(b*√2+c*√3) by linarith,neg_sq]
      linear_combination -hsq - b^2 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 2)) -
        c^2 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3)) - 2*b*c*hmul
    have h2 : (2:ℝ) ∈ K := by simp
    have h3 : (3:ℝ) ∈ K := by simp
    apply excludes6
    rw [he]
    exact K.div_mem (K.sub_mem (K.sub_mem (K.pow_mem ha 2) (K.mul_mem h2 (K.pow_mem hb 2)))
      (K.mul_mem h3 (K.pow_mem hc 2))) (K.mul_mem (K.mul_mem h2 hb) hc)
  have hc' : c = 0 := by
    by_contra hn
    apply excludes3
    rw [show √3 = (-a)/c from (eq_div_iff hn).mpr (by rw [hb'] at h; linarith)]
    exact K.div_mem (K.neg_mem ha) hc
  exact ⟨by simpa [hb',hc'] using h,hb',hc'⟩

/-- The three heights used in the step-roof example are linearly
independent over the field generated by the square root of five. -/
theorem independent :
    LinearIndependent (Subfield.closure ({√5} : Set ℝ)) ![(1:ℝ),√2,√3] := by
  rw [field_eq,Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hf
  change (f 0 : ℝ) * 1 + ((f 1 : ℝ)*√2 + (f 2 : ℝ)*√3) = 0 at hf
  rw [mul_one,← add_assoc] at hf
  obtain ⟨h₀,h₁,h₂⟩ := coefficient_independence (f 0).property (f 1).property (f 2).property hf
  intro i
  fin_cases i
  · exact Subtype.ext h₀
  · exact Subtype.ext h₁
  · exact Subtype.ext h₂

end LightMixing.Flow.Golden
end
end

/-! ## LightMixing.ExamplesRoofWorld -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A measurable roof bounded above and bounded away from zero. -/
structure Roof (Y : Type*) [MeasurableSpace Y] where
  f : Y → ℝ
  measurable : Measurable f
  low : ℝ
  high : ℝ
  pos : 0 < low
  bounds : ∀ y, low ≤ f y ∧ f y ≤ high

namespace Roof
abbrev World (Y : Type*) := Y × ℝ

variable {Y : Type*}

def up (t : ℝ) (w : (World Y)) : (World Y) := (w.1,w.2+t)

theorem up_add (s t : ℝ) (w : (World Y)) : up s (up t w) = up (s+t) w := by
  simp only [up,add_assoc,add_comm t s]

variable [MeasureSpace Y] (F : Roof Y)

def zone : Set (World Y) := {z | z.2 ∈ Ico 0 (F.f z.1)}
abbrev Space := ↥F.zone

theorem zone_measurable : MeasurableSet F.zone :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (F.measurable.comp measurable_fst))

theorem embed : MeasurableEmbedding (Subtype.val : F.Space → (World Y)) :=
  MeasurableEmbedding.subtype_coe F.zone_measurable

instance [StandardBorelSpace Y] : StandardBorelSpace F.Space :=
  F.zone_measurable.standardBorel

theorem up_joint : Measurable (Function.uncurry (up (Y := Y))) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst)

variable [AddCommGroup Y]

def step (a : Y) : Equiv.Perm (World Y) where
  toFun z := (z.1 + a,z.2 - F.f z.1)
  invFun z := (z.1 - a,z.2 + F.f (z.1 - a))
  left_inv z := by simp
  right_inv z := by simp

def jump (a : Y) (n : ℤ) : (World Y) → (World Y) := ⇑((F.step a)^n)

theorem jump_add (a : Y) (m n : ℤ) (w : (World Y)) :
    F.jump a (m+n) w = F.jump a m (F.jump a n w) := by
  rw [jump,zpow_add]
  rfl

theorem jump_zero (a : Y) (w : (World Y)) : F.jump a 0 w = w := by
  rw [jump,zpow_zero]
  rfl

theorem jump_succ (a : Y) (n : ℤ) (w : (World Y)) :
    F.jump a (n+1) w = F.step a (F.jump a n w) := by
  rw [add_comm,F.jump_add,jump,zpow_one]

theorem jump_pred (a : Y) (n : ℤ) (w : (World Y)) :
    F.jump a (n-1) w = (F.step a).symm (F.jump a n w) := by
  rw [sub_eq_neg_add,F.jump_add,jump,zpow_neg,zpow_one]
  rfl

theorem jump_up (a : Y) (n : ℤ) (t : ℝ) (w : (World Y)) :
    F.jump a n (up t w) = up t (F.jump a n w) := by
  induction n using Int.induction_on with
  | zero => rw [F.jump_zero,F.jump_zero]
  | succ i ih =>
    rw [F.jump_succ,F.jump_succ,ih]
    exact Prod.ext rfl (show _ + t - _ = _ - _ + t from add_sub_right_comm _ _ _)
  | pred i ih =>
    rw [F.jump_pred,F.jump_pred,ih]
    exact Prod.ext rfl (add_right_comm _ _ _)

variable [IsProbabilityMeasure (volume : Measure Y)]

omit [AddCommGroup Y] in
theorem up_preserves (t : ℝ) : MeasurePreserving (up (Y := Y) t) volume volume :=
  (MeasurePreserving.id (volume : Measure Y)).prod
    (measurePreserving_add_right (volume : Measure ℝ) t)

variable [MeasurableAdd₂ Y]
    [Measure.IsAddRightInvariant (volume : Measure Y)]

theorem step_preserves (a : Y) : MeasurePreserving (F.step a) volume volume :=
  (measurePreserving_add_right (volume : Measure Y) a).skew_product (g := fun x u ↦ u - F.f x)
    (measurable_snd.sub (F.measurable.comp measurable_fst))
    (Eventually.of_forall fun x ↦ (measurePreserving_sub_right volume (F.f x)).map_eq)

variable [MeasurableSub₂ Y]

theorem step_symm_preserves (a : Y) : MeasurePreserving (F.step a).symm volume volume := by
  let e : (World Y) ≃ᵐ (World Y) := {
    toEquiv := F.step a
    measurable_toFun := (F.step_preserves a).measurable
    measurable_invFun := (measurable_fst.sub measurable_const).prodMk
      (measurable_snd.add (F.measurable.comp (measurable_fst.sub measurable_const))) }
  exact MeasurePreserving.symm e (F.step_preserves a)

theorem jump_preserves (a : Y) (n : ℤ) : MeasurePreserving (F.jump a n) volume volume := by
  induction n using Int.induction_on with
  | zero =>
    rw [show F.jump a 0 = id from funext (F.jump_zero _)]
    exact MeasurePreserving.id _
  | succ i ih =>
    rw [show F.jump a (↑i+1) = F.step a ∘ F.jump a i from funext (F.jump_succ _ _)]
    exact (F.step_preserves _).comp ih
  | pred i ih =>
    rw [show F.jump a (-↑i-1) = (F.step a).symm ∘ F.jump a (-↑i) from funext (F.jump_pred _ _)]
    exact (F.step_symm_preserves _).comp ih


end Roof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofArea -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Y : Type*} [MeasureSpace Y]

namespace Roof
variable (F : Roof Y)


def law : Measure F.Space := (volume F.zone)⁻¹ • volume.comap Subtype.val

theorem chart_law : F.law.map Subtype.val = (volume F.zone)⁻¹ • volume.restrict F.zone := by
  rw [law,Measure.map_smul,F.embed.map_comap,Subtype.range_coe]
  exact F.embed.measurable.aemeasurable

variable [IsProbabilityMeasure (volume : Measure Y)]

theorem zone_pos : volume F.zone ≠ 0 := by
  have hl : (univ : Set Y) ×ˢ Ico 0 F.low ⊆ F.zone := by
    intro w hw
    exact ⟨hw.2.1,hw.2.2.trans_le (F.bounds w.1).1⟩
  intro h
  have hz := measure_mono_null hl h
  simp [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,F.pos.not_ge] at hz

theorem zone_finite : volume F.zone ≠ ∞ := by
  have hh : F.zone ⊆ (univ : Set Y) ×ˢ Ico 0 F.high := by
    intro w hw
    exact ⟨mem_univ _,hw.1,hw.2.trans_le (F.bounds w.1).2⟩
  apply ne_of_lt
  exact (measure_mono hh).trans_lt (by
    simp [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico])

instance law_probability : IsProbabilityMeasure F.law := by
  constructor
  have he := congrArg (fun μ : Measure (World Y) ↦ μ univ) F.chart_law
  simp only [Measure.map_apply F.embed.measurable MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel F.zone_pos F.zone_finite] at he
  exact he

end Roof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofOrbit -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Y : Type*} [MeasureSpace Y] [AddCommGroup Y]

namespace Roof
variable (F : Roof Y)

/-- Each orbit of the skew translation on the infinite strip meets
the half-open roof domain at exactly one integer. -/
theorem orbit_meets (a : Y) (w : (World Y)) : ∃! n : ℤ, F.jump a n w ∈ F.zone := by
  have hpos := F.pos
  let u := fun n ↦ (F.jump a n w).2
  have hs (n : ℤ) : u (n+1) = u n - F.f (F.jump a n w).1 := by
    unfold u
    rw [F.jump_succ]
    rfl
  have hdec : Antitone (fun n ↦ u n + (n : ℝ)*F.low) := by
    apply antitone_int_of_succ_le
    intro n
    rw [hs,Int.cast_add,Int.cast_one]
    linarith [(F.bounds (F.jump a n w).1).1]
  have hmono : StrictAnti u := by
    apply strictAnti_int_of_succ_lt
    intro n
    rw [hs]
    linarith [(F.bounds (F.jump a n w).1).1]
  have hbd : ∃ k, ∀ n, 0 ≤ u n → n ≤ k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (u 0 / F.low)
    have hk' := (div_lt_iff₀ hpos).mp hk
    refine ⟨(k : ℤ),fun n hn ↦ ?_⟩
    by_contra! h
    have h' := hdec (show (0 : ℤ) ≤ n by omega)
    have h'' : (k : ℝ) < n := by exact_mod_cast h
    simp only [Int.cast_zero] at h'
    linarith [mul_lt_mul_of_pos_right h'' hpos]
  have hne : ∃ k, 0 ≤ u k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (-u 0 / F.low)
    have hk' := (div_lt_iff₀ hpos).mp hk
    refine ⟨-(k : ℤ),?_⟩
    have h' := hdec (show -(k : ℤ) ≤ 0 by omega)
    simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast] at h'
    linarith
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  have hnext : u (k+1) < 0 := lt_of_not_ge fun h ↦ (by have := hmax _ h; omega)
  rw [hs] at hnext
  refine ⟨k,⟨hk,sub_neg.mp hnext⟩,?_⟩
  intro m hm
  have hle := hmax m hm.1
  by_contra! hne'
  have h' := hmono.antitone (show m+1 ≤ k by omega)
  rw [hs] at h'
  have hh : u m < F.f (F.jump a m w).1 := hm.2
  linarith

def level (a : Y) (w : (World Y)) := (F.orbit_meets a w).exists.choose

def reduce (a : Y) (w : (World Y)) : F.Space :=
  ⟨F.jump a (F.level a w) w,(F.orbit_meets a w).exists.choose_spec⟩

theorem reduce_eq (a : Y) (w : (World Y)) {n : ℤ} (h : F.jump a n w ∈ F.zone) :
    (F.reduce a w).val = F.jump a n w := by
  rw [← (F.orbit_meets a w).unique (show F.jump a (F.level a w) w ∈ F.zone from (F.reduce a w).property) h]
  rfl

theorem reduce_id (a : Y) (z : F.Space) : F.reduce a z.val = z := by
  apply Subtype.ext
  rw [F.reduce_eq a z.val (n := 0) (by rw [F.jump_zero]; exact z.property),F.jump_zero]

theorem reduce_jump (a : Y) (w : (World Y)) (n : ℤ) :
    F.reduce a (F.jump a n w) = F.reduce a w := by
  let k := F.level a (F.jump a n w)
  have h : F.jump a (k+n) w ∈ F.zone := by
    rw [F.jump_add]
    exact (F.reduce a (F.jump a n w)).property
  apply Subtype.ext
  rw [F.reduce_eq a w h,F.jump_add]
  rfl

theorem reduce_preimage (a : Y) (A : Set F.Space) :
    F.reduce a ⁻¹' A = ⋃ n : ℤ, F.jump a n ⁻¹' (Subtype.val '' A) := by
  ext w
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨F.level a w,F.reduce a w,h,rfl⟩
  · intro h
    obtain ⟨n,z,hz,he⟩ := mem_iUnion.mp h
    change F.reduce a w ∈ A
    rw [← F.reduce_jump a w n,← he,F.reduce_id]
    exact hz

variable [IsProbabilityMeasure (volume : Measure Y)] [MeasurableAdd₂ Y]
    [MeasurableSub₂ Y] [Measure.IsAddRightInvariant (volume : Measure Y)]

theorem reduce_measurable (a : Y) : Measurable (F.reduce a) := by
  intro A hA
  rw [F.reduce_preimage]
  exact MeasurableSet.iUnion fun n ↦
    (F.jump_preserves a n).measurable (F.embed.measurableSet_image' hA)


end Roof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofDescent -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Y : Type*} [MeasureSpace Y] [AddCommGroup Y]

namespace Roof
variable (F : Roof Y)

open scoped Function

def flow (a : Y) (t : ℝ) (x : F.Space) := F.reduce a (up t x.val)

variable [IsProbabilityMeasure (volume : Measure Y)] [MeasurableAdd₂ Y]
    [MeasurableSub₂ Y] [Measure.IsAddRightInvariant (volume : Measure Y)]

theorem flow_joint (a : Y) : Measurable (Function.uncurry (F.flow a)) :=
  (F.reduce_measurable a).comp (up_joint.comp
    (measurable_fst.prodMk (F.embed.measurable.comp measurable_snd)))

section
omit [IsProbabilityMeasure (volume : Measure Y)] [MeasurableAdd₂ Y] [MeasurableSub₂ Y]
    [Measure.IsAddRightInvariant (volume : Measure Y)]

theorem flow_zero (a : Y) (x : F.Space) : F.flow a 0 x = x := by
  rw [flow,show up 0 x.val = x.val by simp [up],F.reduce_id]

theorem flow_add (a : Y) (s t : ℝ) (x : F.Space) : F.flow a (s+t) x = F.flow a s (F.flow a t x) := by
  change F.reduce a (up (s+t) x.val) =
    F.reduce a (up s (F.jump a (F.level a (up t x.val)) (up t x.val)))
  rw [← F.jump_up,F.reduce_jump,up_add]

theorem tiles_disjoint (a : Y) :
    Pairwise (_root_.Disjoint on (fun n : ℤ ↦ F.jump a (-n) ⁻¹' F.zone)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro w hm hn
  exact hmn (neg_injective ((F.orbit_meets a w).unique hm hn))

theorem tiles_cover (a : Y) : (⋃ n : ℤ, F.jump a (-n) ⁻¹' F.zone) = univ := by
  ext w
  refine iff_true_intro ?_
  obtain ⟨n,hn⟩ := (F.orbit_meets a w).exists
  exact mem_iUnion.mpr ⟨-n,by rw [neg_neg]; exact hn⟩

end

theorem descend_area (a : Y) (t : ℝ) {B : Set F.Space} (hB : MeasurableSet B) :
    volume (Subtype.val '' (F.flow a t ⁻¹' B)) = volume (Subtype.val '' B) := by
  let U := Subtype.val '' B
  let C := up t ⁻¹' U
  let D := fun n : ℤ ↦ F.jump a (-n) ⁻¹' F.zone
  let C₀ := fun n : ℤ ↦ F.jump a n ⁻¹' (C ∩ D n)
  have hu : MeasurableSet U := F.embed.measurableSet_image' hB
  have hc : MeasurableSet C := (up_preserves (Y := Y) t).measurable hu
  have hd (n) : MeasurableSet (D n) := (F.jump_preserves a _).measurable F.zone_measurable
  have hf (n) : MeasurableSet (C₀ n) := (F.jump_preserves a _).measurable (hc.inter (hd n))
  have hu' : U ⊆ F.zone := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hF : Pairwise (_root_.Disjoint on C₀) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro w hm hn
    have h' (i) (hi : w ∈ C₀ i) : F.jump a i (up t w) ∈ F.zone := by
      rw [F.jump_up]
      exact hu' hi.1
    exact hmn ((F.orbit_meets a (up t w)).unique (h' _ hm) (h' _ hn))
  have hE : Subtype.val '' (F.flow a t ⁻¹' B) = ⋃ n, C₀ n := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h : up t x.val ∈ F.reduce a ⁻¹' B := hx
      rw [F.reduce_preimage] at h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      apply mem_iUnion.mpr
      refine ⟨n,?_,?_⟩
      · change up t (F.jump a n x.val) ∈ U
        rw [← F.jump_up]
        exact hn
      · change F.jump a (-n) (F.jump a n x.val) ∈ F.zone
        rw [← F.jump_add,neg_add_cancel,F.jump_zero]
        exact x.property
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      have hz : w ∈ F.zone := by
        have hz' : F.jump a (-n) (F.jump a n w) ∈ F.zone := hn.2
        rwa [← F.jump_add,neg_add_cancel,F.jump_zero] at hz'
      refine ⟨⟨w,hz⟩,?_,rfl⟩
      change up t w ∈ F.reduce a ⁻¹' B
      rw [F.reduce_preimage]
      refine mem_iUnion.mpr ⟨n,?_⟩
      rw [mem_preimage,F.jump_up]
      exact hn.1
  have hD : Pairwise (_root_.Disjoint on (fun n ↦ C ∩ D n)) :=
    fun i j hij ↦ (F.tiles_disjoint a hij).mono inter_subset_right inter_subset_right
  have hV (n) : volume (C₀ n) = volume (C ∩ D n) :=
    (F.jump_preserves a _).measure_preimage (hc.inter (hd n)).nullMeasurableSet
  rw [hE,measure_iUnion hF hf]
  simp_rw [hV]
  rw [← measure_iUnion hD (fun n ↦ hc.inter (hd n)),← inter_iUnion,
    show (⋃ n, D n) = univ from F.tiles_cover a,inter_univ]
  exact (up_preserves (Y := Y) t).measure_preimage hu.nullMeasurableSet


end Roof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofModel -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Y : Type*} [MeasureSpace Y] [IsProbabilityMeasure (volume : Measure Y)]
    [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableSub₂ Y]
    [Measure.IsAddRightInvariant (volume : Measure Y)]

namespace Roof
variable (F : Roof Y)

theorem flow_preserves (a : Y) (t : ℝ) : MeasurePreserving (F.flow a t) F.law F.law := by
  have hm : Measurable (F.flow a t) := (F.reduce_measurable a).comp
    ((up_preserves (Y := Y) t).measurable.comp F.embed.measurable)
  refine ⟨hm,?_⟩
  ext B hB
  rw [Measure.map_apply hm hB,law,Measure.smul_apply,Measure.smul_apply,
    F.embed.comap_apply,F.embed.comap_apply,F.descend_area a t hB]

/-- The special flow as a measure-preserving real action on
the half-open suspension. -/
def action (a : Y) : Mixing.System (Multiplicative ℝ) F.Space where
  measure := F.law
  probability := F.law_probability
  act g := F.flow a g.toAdd
  act_one := funext (F.flow_zero a)
  act_mul g k := funext (F.flow_add a g.toAdd k.toAdd)
  preserves g := F.flow_preserves a g.toAdd

def basePoint (x : Y) : F.Space :=
  ⟨(x,0),le_rfl,lt_of_lt_of_le F.pos (F.bounds x).1⟩

section
omit [IsProbabilityMeasure (volume : Measure Y)] [MeasurableAdd₂ Y] [MeasurableSub₂ Y]
    [Measure.IsAddRightInvariant (volume : Measure Y)]

theorem rise (a : Y) (x : Y) (u : ℝ) (hu : u ∈ Ico 0 (F.f x)) :
    (F.flow a u (F.basePoint x)).val = (x,u) := by
  rw [flow,show up u (F.basePoint x).val = (x,u) by simp [up,basePoint]]
  exact congrArg Subtype.val (F.reduce_id a ⟨(x,u),hu⟩)

theorem cross (a : Y) (x : Y) :
    F.flow a (F.f x) (F.basePoint x) = F.basePoint (x + a) := by
  rw [flow,← F.reduce_jump a _ 1]
  have he : F.jump a 1 (up (F.f x) (F.basePoint x).val) = (F.basePoint (x + a)).val := by
    rw [jump,zpow_one]
    change (x + a,0 + F.f x - F.f x) = (x + a,0)
    rw [zero_add,sub_self]
  rw [he,F.reduce_id]

end

def suspension (a : Y) : Suspension (F.action a) volume (fun y ↦ y+a) F.f where
  joint := F.flow_joint a
  chart := Subtype.val
  embedding := F.embed
  base := F.basePoint
  base_measurable := (measurable_id.prodMk measurable_const).subtype_mk
  floor := fun _ ↦ rfl
  coords := fun x ↦ x.property
  rise := F.rise a
  cross := F.cross a
  bounded := ⟨F.low,F.high,F.pos,F.bounds⟩
  dominated := by
    refine ⟨(volume F.zone)⁻¹,ENNReal.inv_ne_top.mpr F.zone_pos,?_⟩
    change F.law.map Subtype.val ≤ _
    rw [F.chart_law,Measure.volume_eq_prod]
    intro A
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self A) bot_le


end Roof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesTimeInheritance -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Multiplicative
open scoped Topology

variable {X : Type*} [MeasurableSpace X] (R : Mixing.System (Multiplicative ℝ) X)

/-- A real flow has no nonzero rigid vector along escaping real times.
The group is given the Euclidean notion of escape. -/
def MildFlow : Prop :=
  ∀ x : meanZero R.measure, ∀ s : ℕ → ℝ, Tendsto (fun j ↦ |s j|) atTop atTop →
    IsRigidAlong R.koopmanZeroRep (fun j ↦ ofAdd (s j)) x → x = 0

def PartiallyRigidFlow (a : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, Tendsto (fun j ↦ |s j|) atTop atTop ∧
    ∀ A : Set X, MeasurableSet A →
      a * R.measure.real A ≤ liminf (fun n ↦ R.measure.real (A ∩ run R (s n) ⁻¹' A)) atTop

variable {R} {t : ℝ}

theorem real_escape (ht : t ≠ 0) {g : ℕ → Multiplicative ℤ} (hg : Tendsto g atTop cofinite) :
    Tendsto (fun j ↦ |(g j).toAdd * t|) atTop atTop := by
  simp_rw [abs_mul]
  apply Tendsto.atTop_mul_const (abs_pos.mpr ht)
  have hg' : Tendsto (fun j ↦ (g j).toAdd) atTop cofinite :=
    Multiplicative.toAdd.injective.tendsto_cofinite.comp hg
  apply tendsto_atTop.2
  intro b
  let N := ⌈b⌉
  filter_upwards [hg'.eventually (show ∀ᶠ k in cofinite, k ∉ Icc (-N) N from
    (finite_Icc (-N) N).compl_mem_cofinite)] with j hj
  have hh : N ≤ |(g j).toAdd| := le_of_not_ge fun he ↦ hj (abs_le.mp he)
  exact (Int.le_ceil b).trans (by exact_mod_cast hh)

theorem MildFlow.time_map (h : MildFlow R) (ht : t ≠ 0) :
    IsMildlyMixing (timeMap R t).koopmanZeroRep := by
  rintro x ⟨g,hg,hx⟩
  exact h x (fun j ↦ (g j).toAdd * t) (real_escape ht hg) hx

theorem real_partial_of_time_map (ht : t ≠ 0) {a : ℝ}
    (h : PartialRigiditySequence (timeMap R t) a) : PartiallyRigidFlow R a := by
  obtain ⟨g,hg,hx⟩ := h
  exact ⟨(fun j ↦ (g j).toAdd * t),real_escape ht hg,hx⟩

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesTorusCover -/

section
noncomputable section
namespace LightMixing.Flow.DoubleRoof
open Filter Set Exchange
open scoped Topology

def Independent (a b : ℝ) : Prop := ∀ k m n : ℤ, k + m * a + n * b = 0 →
  k = 0 ∧ m = 0 ∧ n = 0

variable {a b r : ℝ} {H : AddSubgroup (T × T)}

theorem Independent.irrational (h : Independent a b) : Irrational a := by
  rw [irrational_iff_ne_rational]
  intro x y hy he
  have he' := (eq_div_iff (show (y:ℝ) ≠ 0 by exact_mod_cast hy)).mp he
  exact hy (h (-x) y 0 (by push_cast; linarith)).2.1

theorem Independent.slope (h : Independent a b) (r : ℝ) :
    Irrational r ∨ Irrational (b-a*r) := by
  by_contra! hh
  obtain ⟨hr,hs⟩ := hh
  rw [irrational_iff_ne_rational] at hr hs
  push Not at hr hs
  obtain ⟨x,y,hy,rfl⟩ := hr
  obtain ⟨w,z,hz,he⟩ := hs
  have hy' : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  have hz' : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  field_simp at he
  apply mul_ne_zero hy hz
  exact (h (-(w*y)) (-(x*z)) (y*z) (by push_cast; linarith)).2.2

theorem vertical (hH : IsClosed (H : Set (T × T))) (hr : Irrational r)
    (hm : (0,(r:T)) ∈ H) (y : T) : (0,y) ∈ H := by
  have hd : DenseRange (fun k : ℤ ↦ k • (r:T)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  have hc : IsClosed {t : T | (0,t) ∈ H} := hH.preimage
    (continuous_const.prodMk continuous_id)
  refine closure_minimal ?_ hc (hd y)
  rintro _ ⟨n,rfl⟩
  have he := H.zsmul_mem hm n
  change (n • (0 : T),n • (r:T)) ∈ H at he
  simpa only [smul_zero,mem_ofPred_eq] using he

theorem horizontal (hH : IsClosed (H : Set (T × T))) (hr : Irrational r)
    (hm : ((r:T),0) ∈ H) (x : T) : (x,0) ∈ H := by
  have hd : DenseRange (fun k : ℤ ↦ k • (r:T)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  have hc : IsClosed {t : T | (t,0) ∈ H} := hH.preimage
    (continuous_id.prodMk continuous_const)
  refine closure_minimal ?_ hc (hd x)
  rintro _ ⟨n,rfl⟩
  have he := H.zsmul_mem hm n
  change (n • (r:T),n • (0 : T)) ∈ H at he
  simpa only [smul_zero,mem_ofPred_eq] using he

theorem fill (hH : IsClosed (H : Set (T × T))) (h : Independent a b)
    (hm : ((a:T),(b:T)) ∈ H) {u v : ℝ} (hu : max |u| |v| = 1)
    (hl : ∀ t : ℝ, (((t*u:ℝ):T),((t*v:ℝ):T)) ∈ H) (p : T × T) : p ∈ H := by
  have hv : ∀ y, (0,y) ∈ H := by
    by_cases h0 : u = 0
    · have hv0 : v ≠ 0 := by intro hv0; norm_num [h0,hv0] at hu
      intro y
      simpa only [h0,mul_zero,AddCircle.coe_zero,div_mul_cancel₀ _ hv0,coe_rep]
        using hl (rep y / v)
    let r := v/u
    have hs (t : ℝ) : ((t:T),((t*r:ℝ):T)) ∈ H := by
      simpa only [div_mul_cancel₀ _ h0, show t / u * v = t*r by
        unfold r; field_simp] using hl (t/u)
    rcases h.slope r with hr | hr
    · apply vertical hH hr
      have he : ((1:ℝ):T) = 0 := by simp
      simpa [he] using hs 1
    · apply vertical hH hr
      simpa only [Prod.mk_sub_mk,sub_self,AddCircle.coe_sub] using H.sub_mem hm (hs a)
  have hx : ((a:T),0) ∈ H := by
    simpa only [Prod.mk_sub_mk,sub_zero,sub_self] using H.sub_mem hm (hv (b:T))
  simpa using H.add_mem (horizontal hH h.irrational hx p.1) (hv p.2)

end LightMixing.Flow.DoubleRoof
end
end

/-! ## LightMixing.ExamplesTorusLine -/

section
noncomputable section
namespace LightMixing.Flow.DoubleRoof
open Filter Set Exchange
open scoped Topology

theorem round_scale (t : ℝ) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hp : ∀ n, 0 < d n) :
    Tendsto (fun n ↦ (⌊t / d n⌋ : ℝ) * d n) atTop (𝓝 t) := by
  have hl : Tendsto (fun n ↦ t - d n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    have h := (div_lt_iff₀ (hp n)).mp (Int.lt_floor_add_one (t / d n))
    dsimp
    linarith
  · exact fun n ↦ (le_div_iff₀ (hp n)).mp (Int.floor_le _)

theorem normalized_direction {x y d : ℕ → ℝ} (h : ∀ n, max |x n| |y n| = d n)
    (hp : ∀ n, 0 < d n) :
    ∃ (u v : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ max |u| |v| = 1 ∧
      Tendsto (fun n ↦ x (φ n) / d (φ n)) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ y (φ n) / d (φ n)) atTop (𝓝 v) := by
  let w := fun n ↦ (x n/d n,y n/d n)
  have he (n) : max |(w n).1| |(w n).2| = 1 := by
    simp only [w,abs_div,abs_of_pos (hp n)]
    rcases max_choice |x n| |y n| with h'|h'
    · rw [max_eq_left (div_le_div_of_nonneg_right (max_eq_left_iff.mp h') (hp n).le),
        ← h',h n,div_self (hp n).ne']
    · rw [max_eq_right (div_le_div_of_nonneg_right (max_eq_right_iff.mp h') (hp n).le),
        ← h',h n,div_self (hp n).ne']
  let I := Icc (-1:ℝ) 1
  have hw (n) : w n ∈ I ×ˢ I := by
    obtain ⟨h1,h2⟩ := max_le_iff.mp (he n).le
    exact ⟨abs_le.mp h1,abs_le.mp h2⟩
  obtain ⟨⟨u,v⟩,_,φ,hφ,hc⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hw
  refine ⟨u,v,φ,hφ,?_,hc.fst_nhds,hc.snd_nhds⟩
  exact tendsto_nhds_unique (hc.fst_nhds.abs.max hc.snd_nhds.abs)
    (tendsto_const_nhds.congr fun n ↦ (he (φ n)).symm)

variable {H : AddSubgroup (T × T)}

/-- A closed subgroup with nonzero lifts converging to zero contains
the projection of a real line. -/
theorem contains_line (hH : IsClosed (H : Set (T × T))) {x y : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) (hn : ∀ j, x j ≠ 0)
    (hm : ∀ j, ((x j:T),(y j:T)) ∈ H) :
    ∃ u v : ℝ, max |u| |v| = 1 ∧ ∀ t : ℝ, (((t*u:ℝ):T),((t*v:ℝ):T)) ∈ H := by
  let d := fun j ↦ max |x j| |y j|
  have hp (j) : 0 < d j := (abs_pos.mpr (hn j)).trans_le (le_max_left _ _)
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hx.abs.max hy.abs
  obtain ⟨u,v,φ,hφ,he,h1,h2⟩ := normalized_direction (x := x) (y := y)
    (fun _ ↦ rfl) hp
  refine ⟨u,v,he,fun t ↦ ?_⟩
  let m := fun j ↦ ⌊t / d (φ j)⌋
  have ht := (round_scale t hd hp).comp hφ.tendsto_atTop
  have cv {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto (fun j ↦ z (φ j) / d (φ j)) atTop (𝓝 a)) :
      Tendsto (fun j ↦ m j • (z (φ j) : T)) atTop (𝓝 (((t*a):ℝ):T)) := by
    apply (((AddCircle.continuous_mk' 1).tendsto _).comp (ht.mul hz)).congr
    intro j
    change ((((m j : ℝ) * d (φ j) * (z (φ j) / d (φ j))) : ℝ) : T) = _
    rw [mul_assoc,mul_div_cancel₀ _ (hp _).ne',← zsmul_eq_mul,AddCircle.coe_zsmul]
  exact hH.mem_of_tendsto ((cv h1).prodMk_nhds (cv h2))
    (Eventually.of_forall fun j ↦ H.zsmul_mem (hm (φ j)) (m j))

end LightMixing.Flow.DoubleRoof
end
end

/-! ## LightMixing.ExamplesTorusErgodic -/

section
noncomputable section
namespace LightMixing.Flow.DoubleRoof
open Filter Set Exchange
open scoped Topology

open Mixing MeasureTheory

variable {a b : ℝ}

theorem ergodic_translation (h : Independent a b)
    (r : ℕ → Approx a) (s : ℕ → Approx b)
    (hr : Tendsto (fun j ↦ (r j).q) atTop atTop) (hs : ∀ j, (r j).q = (s j).q) :
    Ergodic (rot2 a b) volume := by
  let d : T × T := ((a:T),(b:T))
  let H := (AddSubgroup.zmultiples d).topologicalClosure
  have hH : IsClosed (H : Set (T × T)) := AddSubgroup.isClosed_topologicalClosure _
  have hm : d ∈ H := by
    apply subset_closure
    exact AddSubgroup.mem_zmultiples d
  have hs' : Tendsto (fun j ↦ (s j).q) atTop atTop := by simp_rw [← hs]; exact hr
  have hn (j) : (r j).q * a - (r j).p ≠ 0 := by
    intro he
    have hh : ((r j).q : ℝ) ≠ 0 := by exact_mod_cast (r j).pos.ne'
    apply (irrational_iff_ne_rational _).mp h.irrational (r j).p (r j).q
      (by exact_mod_cast (r j).pos.ne')
    push_cast
    exact (eq_div_iff hh).mpr (by linarith)
  have hm' (j) : ((((r j).q*a - (r j).p:ℝ):T),(((s j).q*b - (s j).p:ℝ):T)) ∈ H := by
    simp only [AddCircle.coe_sub,coe_int,sub_zero,← nsmul_eq_mul,
      AddCircle.coe_nsmul,← hs]
    exact H.nsmul_mem hm _
  obtain ⟨u,v,hu,hl⟩ := contains_line hH (drift_tendsto r hr) (drift_tendsto s hs') hn hm'
  have hd : DenseRange (fun k : ℤ ↦ k • d) := by
    intro x
    rw [← AddSubgroup.coe_zmultiples]
    exact fill hH h hm hu hl x
  rw [show rot2 a b = (d+·) by funext x; exact add_comm _ _]
  exact ergodic_add_left_of_denseRange_zsmul hd ((volume : Measure T).prod volume)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {R : Mixing.System (Multiplicative ℝ) X}

/-- All nonzero time maps for the pair of Thue–Morse rotations
have full support factor. -/
theorem keane_support (E : Keane.Expansion)
    (S : Suspension R volume (rot2 (E.x 0) (Int.fract (1 / E.x 0))) roof2)
    {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) := by
  rw [E.shifted] at S
  have h : Independent (E.x 0) (E.x 1) := E.independent
  exact full2 S h.irrational (ergodic_translation h (E.r 0) (E.r 1) (E.escape 0) E.common)
    (E.r 0) (E.r 1) (E.escape 0) E.common ht

end LightMixing.Flow.DoubleRoof
end
end

/-! ## LightMixing.ExamplesRotationType -/

section
noncomputable section
namespace LightMixing.Flow
open Real Set Mixing MeasureTheory Exchange

def fractionalTail (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => Int.fract (1 / fractionalTail a n)

/-- Boundedness of the positive partial quotients. -/
def BoundedQuotients (a : ℝ) : Prop :=
  ∃ k : ℕ, ∀ n, fractionalTail a n ∈ Ioo (0:ℝ) 1 ∧
    ⌊1 / fractionalTail a n⌋ ∈ Icc (1:ℤ) k

theorem keane_bounded (E : Keane.Expansion) (j : ℕ) :
    BoundedQuotients (E.x j) := by
  have he (n : ℕ) : fractionalTail (E.x j) n = E.x (j+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fractionalTail,ih,E.shifted,add_assoc]
  refine ⟨2,fun n ↦ ?_⟩
  rw [he,E.digit_eq]
  refine ⟨E.unit _,?_⟩
  rcases Keane.digit_values (j+n) with h|h <;> norm_num [h]

namespace Golden

def angle := (√5 - 1)/2

theorem unit : angle ∈ Ioo (0:ℝ) 1 := by
  unfold angle
  constructor <;> nlinarith [sqFive,sqrt_nonneg 5]

theorem irrational : Irrational angle := by
  rintro ⟨q,hq⟩
  apply irrFive
  refine ⟨2*q+1,?_⟩
  unfold angle at hq
  push_cast
  linarith

theorem bounded : BoundedQuotients angle := by
  have hr : 1 / angle = 1 + angle := by
    apply (div_eq_iff unit.1.ne').mpr
    unfold angle
    linarith [sqFive]
  have he (n : ℕ) : fractionalTail angle n = angle := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [fractionalTail,ih,hr,Int.fract_one_add,Int.fract_eq_self.mpr ⟨unit.1.le,unit.2⟩]
  refine ⟨1,fun n ↦ ?_⟩
  rw [he,hr]
  refine ⟨unit,?_⟩
  have h : ⌊1 + angle⌋ = (1:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith [unit.1],by linarith [unit.2]⟩
  simp [h]

theorem half :
    (∃ a b : ℚ, (1/2:ℝ) = a + b * angle) ∧
      ¬ ∃ m n : ℤ, (1/2:ℝ) = m + n * angle := by
  refine ⟨⟨1/2,0,by norm_num⟩,?_⟩
  rintro ⟨m,n,h⟩
  by_cases hn : n = 0
  · have hm : (2:ℤ) * m = 1 := by
      rw [hn] at h
      exact_mod_cast (show (2:ℝ) * m = 1 by push_cast at h; linarith)
    omega
  apply irrational
  refine ⟨(1/2 - (m:ℚ)) / n,?_⟩
  push_cast
  apply (div_eq_iff (show (n:ℝ) ≠ 0 by exact_mod_cast hn)).mpr
  linarith

end Golden
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofApplications -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Exchange LinearRoof

namespace Golden
open StepFlow

def ceiling : Roof T where
  f := threeStep angle
  measurable := by
    unfold threeStep
    have h (c : ℝ) : Measurable (fun x : T ↦ if rep x < c then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt rep_measurable measurable_const)
        measurable_const measurable_const
    exact (measurable_const.add (measurable_const.mul (h _))).add (measurable_const.mul (h _))
  low := 1
  high := 1 + Real.sqrt 2 + Real.sqrt 3
  pos := one_pos
  bounds x := by
    unfold threeStep
    split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg 2,Real.sqrt_nonneg 3]

def special := ceiling.action (angle:T)

/-- The actual half-open suspension with the three-level roof. -/
theorem support_and_finite {t : ℝ} (ht : t ≠ 0) :
    (timeMap special t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      ∃ p ∈ freeUltrafilters (Multiplicative ℤ), FiniteTimeLimit special t p :=
  three_step_flow (ceiling.suspension (angle:T)) irrational ⟨unit.1.le,unit.2.le⟩ ht

end Golden

namespace DoubleRoof

def ceiling : Roof (T × T) where
  f := roof2
  measurable :=
    (measurable_const.add (rep_measurable.comp measurable_fst)).add
      (measurable_const.mul (rep_measurable.comp measurable_snd))
  low := 1
  high := 2 + Real.sqrt 2
  pos := one_pos
  bounds x := by
    unfold roof2
    constructor
    · linarith [(rep_mem x.1).1,mul_nonneg (Real.sqrt_nonneg 2) (rep_mem x.2).1]
    · linarith [(rep_mem x.1).2,mul_le_mul_of_nonneg_left (rep_mem x.2).2.le
        (Real.sqrt_nonneg 2)]

local instance : Measure.IsAddRightInvariant (volume : Measure (T × T)) :=
  inferInstanceAs (Measure.IsAddRightInvariant ((volume : Measure T).prod volume))

def special (a b : ℝ) := ceiling.action ((a:T),(b:T))

theorem support (E : Keane.Expansion) {t : ℝ} (ht : t ≠ 0) :
    (timeMap (special (E.x 0) (Int.fract (1 / E.x 0))) t).IsSupportGenerated
      (freeUltrafilters (Multiplicative ℤ)) :=
  keane_support E (ceiling.suspension _) ht

end DoubleRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesRoofTheorem -/

section
noncomputable section
namespace LightMixing.Flow.Roof
open Mixing MeasureTheory Set Filter Suspension TopologicalSpace
open scoped ENNReal Topology

variable {Y : Type*} [MeasureSpace Y] [IsProbabilityMeasure (volume : Measure Y)]
    [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableSub₂ Y]
    [Measure.IsAddRightInvariant (volume : Measure Y)]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] [StandardBorelSpace Y] [Infinite Y] [(volume : Measure Y).IsOpenPosMeasure]
    [ContinuousAdd Y]

/-- Proposition 5.12 with the suspension constructed explicitly.
The underlying probability is normalized area under the graph.
The only hypotheses on the roof are bounded positive height,
measurability and the Birkhoff sum bound along the specified returns. -/
theorem concrete (F : Roof Y) {b : Y}
    (he : Ergodic (fun y ↦ y + b) volume)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hconv : Tendsto (fun j ↦ q j • b) atTop (𝓝 0))
    {a : ℝ} (hb : BoundedDeviation volume (fun y ↦ y + b) F.f q a)
    {t : ℝ} (ht : t ≠ 0) :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      (timeMap (F.action b) t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      (∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ IsCompact τ.support ∧
        CompactAverage (F.action b) t p τ) ∧
      (FiniteValues volume (fun j ↦ totalRoof (fun y ↦ y + b) F.f (q j)) →
        FiniteTimeLimit (F.action b) t p) :=
  proposition5_12 (F.suspension b) he hq hconv hb ht

end LightMixing.Flow.Roof
end
end
