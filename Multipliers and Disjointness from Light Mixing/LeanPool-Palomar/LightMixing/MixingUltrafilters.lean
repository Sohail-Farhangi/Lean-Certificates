module

public import LightMixing.GaussianLaws
public import LightMixing.MildExample
public import LightMixing.SupportFactors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.GaussianTransfer -/

/-! # Transfer of event correlations through factors -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Gaussian

noncomputable section

variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    {S : Mixing.System G X} {T : Mixing.System G Y} (F : FactorMap S T)

def FullEvents : Prop :=
  ∀ A : Set X, MeasurableSet A → ∃ B : Set Y, MeasurableSet B ∧ F.toFun ⁻¹' B =ᵐ[S.measure] A

variable {A B : Set X} {A' B' : Set Y}

theorem event_probability (ha : MeasurableSet A') (hea : F.toFun ⁻¹' A' =ᵐ[S.measure] A) :
    T.measure A' = S.measure A :=
  (F.preserves.measure_preimage ha.nullMeasurableSet).symm.trans (measure_congr hea)

theorem event_correlation (ha : MeasurableSet A') (hb : MeasurableSet B')
    (hea : F.toFun ⁻¹' A' =ᵐ[S.measure] A) (heb : F.toFun ⁻¹' B' =ᵐ[S.measure] B) :
    (fun g ↦ T.measure.real (A' ∩ T.act g ⁻¹' B')) =
    (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) := by
  funext g
  apply congrArg ENNReal.toReal
  apply event_probability F (ha.inter ((T.preserves g).measurable hb))
  rw [preimage_inter, ← preimage_comp, ← F.equivariant, preimage_comp]
  filter_upwards [hea, (S.preserves g).quasiMeasurePreserving.preimage_ae_eq heb] with x hx hy
  exact congrArg₂ And hx hy

include F in
theorem light_factor (h : S.IsLightlyMixing) : T.IsLightlyMixing := by
  intro A B ha hb hA hB
  have ea : F.toFun ⁻¹' A =ᵐ[S.measure] F.toFun ⁻¹' A := EventuallyEq.rfl
  have eb : F.toFun ⁻¹' B =ᵐ[S.measure] F.toFun ⁻¹' B := EventuallyEq.rfl
  rw [event_probability F ha ea] at hA
  rw [event_probability F hb eb] at hB
  obtain ⟨c,hc,he⟩ := h _ _ (F.preserves.measurable ha) (F.preserves.measurable hb) hA hB
  refine ⟨c,hc,?_⟩
  exact he.mono fun g hg ↦ hg.trans_eq (congrFun (event_correlation F ha hb ea eb) g).symm

theorem FullEvents.light_iff (hF : FullEvents F) :
    T.IsLightlyMixing ↔ S.IsLightlyMixing := by
  refine ⟨?_, light_factor F⟩
  intro h A B ha hb hA hB
  obtain ⟨A',ha',ea⟩ := hF A ha
  obtain ⟨B',hb',eb⟩ := hF B hb
  rw [← event_probability F ha' ea] at hA
  rw [← event_probability F hb' eb] at hB
  obtain ⟨c,hc,he⟩ := h _ _ ha' hb' hA hB
  refine ⟨c,hc,?_⟩
  exact he.mono fun g hg ↦ hg.trans_eq (congrFun (event_correlation F ha' hb' ea eb) g)

theorem event_tendsto_iff (p : Ultrafilter G) (ha : MeasurableSet A') (hb : MeasurableSet B')
    (hea : F.toFun ⁻¹' A' =ᵐ[S.measure] A) (heb : F.toFun ⁻¹' B' =ᵐ[S.measure] B) :
    Tendsto (fun g ↦ T.measure.real (A' ∩ T.act g ⁻¹' B')) (p : Filter G)
      (𝓝 (T.measure.real A' * T.measure.real B')) ↔
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (S.measure.real A * S.measure.real B)) := by
  rw [event_correlation F ha hb hea heb]
  simp only [Measure.real, event_probability F ha hea, event_probability F hb heb]

theorem FullEvents.mixing_iff (hF : FullEvents F) (P : Set (Ultrafilter G)) :
    T.IsUMixing P ↔ S.IsUMixing P := by
  rw [T.isUMixing_iff_events, S.isUMixing_iff_events]
  constructor
  · intro h p hp A B ha hb
    obtain ⟨A',ha',ea⟩ := hF A ha
    obtain ⟨B',hb',eb⟩ := hF B hb
    exact (event_tendsto_iff F p ha' hb' ea eb).mp (h p hp _ _ ha' hb')
  · intro h p hp A B ha hb
    exact (event_tendsto_iff F p ha hb EventuallyEq.rfl EventuallyEq.rfl).mpr
      (h p hp _ _ (F.preserves.measurable ha) (F.preserves.measurable hb))

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianTheoremB -/

/-! # Gaussian replacement on standard Borel spaces and Theorem B -/

section

open MeasureTheory Filter Set Mixing TopologicalSpace
open scoped Topology

namespace LightMixing

open Gaussian

universe u

variable {G : Type u} [CommGroup G] [Countable G]

/-- Standard Borel form of Theorem 3.3. A single countable family of
coordinates detects all events and all ultrafilters simultaneously. -/
theorem theorem3_3_standard {X : Type*} [MeasurableSpace X] (S : Mixing.System G X)
    [MeasureTheory.IsSeparable S.measure] :
    ∃ Y : Mixing.System G (G × ℕ → ℝ),
      (∀ F : Set (Ultrafilter G), Y.IsUMixing F ↔ S.IsUMixing F) ∧
      (Y.IsLightlyMixing ↔ IsMildlyMixing S.koopmanZeroRep) := by
  obtain ⟨γ,hγ,hg,hm,hl⟩ := theorem3_3 S
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 S.measure) := inferInstance
  have : SecondCountableTopology (meanZero S.measure) := inferInstance
  have : SecondCountableTopology (koopmanReal S).real := inferInstance
  obtain ⟨d,hd⟩ := exists_dense_seq (koopmanReal S).real
  let U := (koopmanReal S).rep
  let F := standardFactor hg U d
  have hf : FullEvents F := fun _ hA ↦ lift_event hg U d hd hA
  exact ⟨standardAction hg U d, fun P ↦ (hf.mixing_iff F P).trans (hm P),
    (hf.light_iff F).trans hl⟩

/-- Theorem B, first assertion, for every countable abelian group.
The input may even be a completion of a standard probability space. -/
theorem theoremB {F : Set (Ultrafilter G)}
    (h : ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (S : Mixing.System G X),
      S.IsLightlyMixing → S.IsUMixing F)
    {Y : Type*} [MeasurableSpace Y] (T : Mixing.System G Y)
    [MeasureTheory.IsSeparable T.measure] (hm : IsMildlyMixing T.koopmanZeroRep) :
    T.IsUMixing F := by
  obtain ⟨S,hF,hL⟩ := theorem3_3_standard T
  exact (hF F).mp (h _ S (hL.mpr hm))

/-- In any group admitting a mildly but non-lightly mixing example, no
family of ultrafilters recognizes light mixing. -/
theorem no_family_of_example {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (S : Mixing.System G X) (hm : IsMildlyMixing S.koopmanZeroRep) (hl : ¬ S.IsLightlyMixing)
    (F : Set (Ultrafilter G)) :
    ¬ ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (T : Mixing.System G Y),
      T.IsLightlyMixing ↔ T.IsUMixing F := by
  intro h
  exact hl ((h X S).mpr (theoremB (fun Y _ _ T ↦ (h Y T).mp) S hm))

end LightMixing
end

/-! ## LightMixing.GaussianLabels -/

/-! # A matching of disjoint pairs and independent finite labels -/

section

open Finset Function

namespace LightMixing.Labels

noncomputable section

variable {I L : Type*}

/-- Greedily selecting disjoint directed pairs loses at most a factor of three. -/
theorem matching (e : Equiv.Perm I) (hne : ∀ i, e i ≠ i) (s : Finset I) :
    ∃ t : Finset I, t ⊆ s ∧ Disjoint t (t.map e.toEmbedding) ∧ s.card ≤ 3 * t.card := by
  classical
  let F := s.powerset.filter (fun t ↦ Disjoint t (t.map e.toEmbedding))
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨t,ht,hm⟩ := F.exists_max_image card hF
  obtain ⟨hs,hd⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hs
  refine ⟨t,ht',hd,?_⟩
  have hc : s ⊆ t ∪ t.map e.toEmbedding ∪ t.map e.symm.toEmbedding := by
    intro i hi
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hi' : e i ∉ t := fun h ↦ hn.2 (mem_map.mpr ⟨e i,h,e.symm_apply_apply _⟩)
    have hdi : Disjoint (insert i t) ((insert i t).map e.toEmbedding) := by
      rw [map_insert, disjoint_insert_left, disjoint_insert_right]
      exact ⟨fun h ↦ (mem_insert.mp h).elim (Ne.symm (hne i)) hn.1.2,hi',hd⟩
    have hh := hm (insert i t) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ht'),hdi⟩)
    rw [card_insert_of_notMem hn.1.1] at hh
    omega
  refine (card_le_card hc).trans ((card_union_le _ _).trans ?_)
  have h := card_union_le t (t.map e.toEmbedding)
  simp only [card_map] at h ⊢
  omega

variable [Fintype I] [DecidableEq I] [Fintype L] (p : L → ℝ)

def weight (x : I → L) := ∏ i, p (x i)

def avg (f : (I → L) → ℝ) := ∑ x, weight p x * f x

theorem avg_one (hp : ∑ y, p y = 1) : avg p (fun _ : I → L ↦ 1) = 1 := by
  simpa [avg, weight, hp] using
    (Fintype.prod_sum (κ := fun _ : I ↦ L) (fun _ ↦ p)).symm

def swapLetter (i : I) : Equiv.Perm ((I → L) × L) :=
  let f (z : (I → L) × L) := (update z.1 i z.2, z.1 i)
  have h : Involutive f := by
    rintro ⟨x,a⟩
    simp [f, update_idem]
  h.toPerm

omit [Fintype L] in
theorem swap_weight (i : I) (x : I → L) (y : L) :
    weight p (update x i y) * p (x i) = weight p x * p y := by
  have h : ∏ j ∈ univ.erase i, p (update x i y j) = ∏ j ∈ univ.erase i, p (x j) :=
    prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
  rw [weight, weight, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j ↦ p (x j)) (mem_univ i), h, update_self]
  ring

/-- Resampling a letter integrates it independently of any function of
the other letters. -/
theorem avg_letter (hp : ∑ y, p y = 1) (i : I) (F : (I → L) → ℝ)
    (hf : ∀ x y, F (update x i y) = F x) (f : L → ℝ) :
    avg p (fun x ↦ F x * f (x i)) = avg p F * (∑ y, p y * f y) := by
  calc
    _ = ∑ z : (I → L) × L, (weight p z.1 * (F z.1 * f (z.1 i))) * p z.2 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, hp, mul_one, avg]
    _ = ∑ z : (I → L) × L, (weight p z.1 * F z.1) * (p z.2 * f z.2) := by
      refine Fintype.sum_equiv (swapLetter i) _ _ ?_
      rintro ⟨x,y⟩
      change weight p x * (F x * f (x i)) * p y =
        weight p (update x i y) * F (update x i y) * (p (x i) * f (x i))
      rw [hf]
      calc
        _ = weight p x * p y * (F x * f (x i)) := by ring
        _ = _ := by rw [← swap_weight p i x y]; ring
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, ← sum_mul, avg]

end
end LightMixing.Labels
end

/-! ## LightMixing.GaussianPair -/

/-! # Simultaneous lower bounds for label patterns on disjoint pairs -/

section

open Finset Function

namespace LightMixing.Labels

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (p : L → ℝ) (hp : ∑ y, p y = 1)

def hit (a b : L) (i j : I) (x : I → L) : ℝ :=
  if x i = a ∧ x j = b then 1 else 0

include hp in
theorem avg_hit (a b : L) (i j : I) (hne : i ≠ j) (F : (I → L) → ℝ)
    (hi : ∀ x y, F (update x i y) = F x)
    (hj : ∀ x y, F (update x j y) = F x) :
    avg p (fun x ↦ F x * hit a b i j x) = avg p F * p a * p b := by
  let A (u : L) : ℝ := if u = a then 1 else 0
  let B (u : L) : ℝ := if u = b then 1 else 0
  have he : (fun x ↦ F x * hit a b i j x) = fun x ↦ (F x * A (x i)) * B (x j) := by
    funext x
    by_cases ha : x i = a <;> by_cases hb : x j = b <;> simp [A,B,hit,ha,hb]
  have hu (x : I → L) (y : L) : F (update x j y) * A (update x j y i) = F x * A (x i) := by
    rw [hj, update_of_ne hne]
  rw [he, avg_letter p hp j (fun x ↦ F x * A (x i)) hu B, avg_letter p hp i F hi A]
  simp [A,B]

include hp in
theorem avg_penalty (a b : L) (i j : I) (hne : i ≠ j) (F : (I → L) → ℝ)
    (hi : ∀ x y, F (update x i y) = F x)
    (hj : ∀ x y, F (update x j y) = F x) :
    avg p (fun x ↦ F x * Real.exp (-hit a b i j x)) =
      avg p F * (1 - (1 - Real.exp (-1)) * p a * p b) := by
  have he : avg p (fun x ↦ F x * Real.exp (-hit a b i j x)) =
      avg p F - (1 - Real.exp (-1)) * avg p (fun x ↦ F x * hit a b i j x) := by
    rw [avg,avg,avg,mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold hit
    split <;> simp
    ring
  rw [he, avg_hit p hp a b i j hne F hi hj]
  ring

def count (e : Equiv.Perm I) (s : Finset I) (a b : L) (x : I → L) :=
  ∑ i ∈ s, hit a b i (e i) x

omit [Fintype I] [Fintype L] in
theorem count_update (e : Equiv.Perm I) (s : Finset I) (a b : L) (i : I)
    (hi : i ∉ s) (hi' : i ∉ s.map e.toEmbedding) (x : I → L) (y : L) :
    count e s a b (update x i y) = count e s a b x := by
  apply sum_congr rfl
  intro k hk
  have hn : k ≠ i := fun h ↦ hi (h ▸ hk)
  have hm : e k ≠ i := fun h ↦ hi' (mem_map.mpr ⟨k,hk,h⟩)
  rw [hit,hit,update_of_ne hn,update_of_ne hm]

include hp in
theorem avg_count (e : Equiv.Perm I) (s : Finset I) (a b : L)
    (hd : Disjoint s (s.map e.toEmbedding)) :
    avg p (fun x ↦ Real.exp (-count e s a b x)) =
      (1 - (1 - Real.exp (-1)) * p a * p b) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simpa [count] using (avg_one (I := I) p hp)
  | @insert i s hi ih =>
    rw [map_insert, disjoint_insert_left, disjoint_insert_right] at hd
    obtain ⟨h₁,h₂,h₃⟩ := hd
    have h₄ : e i ∉ s.map e.toEmbedding := by
      intro h
      obtain ⟨k,hk,he⟩ := mem_map.mp h
      exact hi ((e.injective he) ▸ hk)
    have h₅ : i ≠ e i := fun h ↦ h₁ (mem_insert.mpr (Or.inl h))
    have h₆ : i ∉ s.map e.toEmbedding := fun h ↦ h₁ (mem_insert_of_mem h)
    have he : (fun x ↦ Real.exp (-count e (insert i s) a b x)) =
        fun x ↦ Real.exp (-count e s a b x) * Real.exp (-hit a b i (e i) x) := by
      funext x
      rw [count,count,sum_insert hi,neg_add,Real.exp_add,mul_comm]
    rw [he,avg_penalty p hp a b i (e i) h₅ (fun x ↦ Real.exp (-count e s a b x))
      (fun x y ↦ by rw [count_update e s a b i hi h₆])
      (fun x y ↦ by rw [count_update e s a b (e i) h₂ h₄]), ih h₃,card_insert_of_notMem hi,pow_succ]

end
end LightMixing.Labels
end

/-! ## LightMixing.GaussianPattern -/

/-! # Simultaneous pattern counts in a finite block -/

section

open Finset Function

namespace LightMixing.Labels

noncomputable section

variable {I L R : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (p : L → ℝ) (hp : ∑ y, p y = 1) (hnn : ∀ y, 0 ≤ p y)

def lossRate := 1/2 - Real.exp (-1)

theorem lossRate_pos : 0 < lossRate := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]
  rw [lossRate, sub_pos, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
include hnn in
theorem weight_nonneg (x : I → L) : 0 ≤ weight p x :=
  prod_nonneg fun _ _ ↦ hnn _

omit [Fintype I] [DecidableEq I] [DecidableEq L] in
include hp hnn in
theorem prob_le (a : L) : p a ≤ 1 := by
  rw [← hp]
  exact single_le_sum (f := p) (fun i _ ↦ hnn i) (mem_univ _)

include hp hnn in
theorem penalty_bound (e : Equiv.Perm I) (s : Finset I) (a b : L)
    (hd : Disjoint s (s.map e.toEmbedding)) :
    avg p (fun x ↦ Real.exp (p a * p b * s.card / 2 - count e s a b x)) ≤
      Real.exp (-lossRate * p a * p b * s.card) := by
  let c := 1 - (1 - Real.exp (-1)) * p a * p b
  have hc : 0 ≤ c := by
    apply sub_nonneg.mpr
    have he := (sub_le_self (1:ℝ) (Real.exp_pos (-1)).le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (hnn a)) (hnn b)).trans
      (by rw [one_mul]; exact (mul_le_mul (prob_le p hp hnn a) (prob_le p hp hnn b)
        (hnn b) zero_le_one).trans_eq (one_mul _))
  have h₁ : c ≤ Real.exp (-(1 - Real.exp (-1)) * p a * p b) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold c
    linarith
  have h₂ := pow_le_pow_left₀ hc h₁ s.card
  rw [← Real.exp_nat_mul] at h₂
  calc
    _ = Real.exp (p a * p b * s.card / 2) *
        avg p (fun x ↦ Real.exp (-count e s a b x)) := by
      rw [avg,avg,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ Real.exp (p a * p b * s.card / 2) *
        Real.exp (s.card * (-(1 - Real.exp (-1)) * p a * p b)) := by
      rw [avg_count p hp e s a b hd]
      exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, lossRate]; congr 1; ring

include hp hnn in
theorem simultaneous (r : Finset R) (e : R → Equiv.Perm I) (s : R → Finset I)
    (a b : R → L) (hd : ∀ i ∈ r, Disjoint (s i) ((s i).map (e i).toEmbedding))
    (hsmall : (∑ i ∈ r, Real.exp (-lossRate * p (a i) * p (b i) * (s i).card)) < 1) :
    ∃ x : I → L, ∀ i ∈ r, p (a i) * p (b i) * (s i).card / 2 ≤
      count (e i) (s i) (a i) (b i) x := by
  let D (i : R) (x : I → L) := Real.exp (p (a i) * p (b i) * (s i).card / 2 -
      count (e i) (s i) (a i) (b i) x)
  by_contra! h
  have bad (x : I → L) : 1 ≤ ∑ i ∈ r, D i x := by
    obtain ⟨i,hi,he⟩ := h x
    exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr he.le)).trans
      (single_le_sum (f := fun j ↦ D j x) (fun _ _ ↦ (Real.exp_pos _).le) hi)
  have hb : 1 ≤ ∑ i ∈ r, avg p (D i) := by
    rw [← avg_one (I := I) p hp]
    simp only [avg]
    rw [sum_comm (s := r)]
    apply sum_le_sum
    intro x _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bad x) (weight_nonneg p hnn x)
  exact hsmall.not_ge (hb.trans (sum_le_sum fun i hi ↦
    penalty_bound p hp hnn (e i) (s i) (a i) (b i) (hd i hi)))

end
end LightMixing.Labels
end

/-! ## LightMixing.GaussianChoose -/

/-! # Sufficiently large blocks admit simultaneous prescribed transitions -/

section

open Finset Function Filter
open scoped Topology

namespace LightMixing.Labels

noncomputable section

variable {L : Type*} [Fintype L] (p : L → ℝ) (hp : ∑ y, p y = 1) (hpos : ∀ y, 0 < p y)

include hpos in
/-- Uniform exponential tail after summing over the nonidentity translations
of a finite quotient and all the finitely many old labels. -/
theorem small_tail (b : L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a : L, N * (Fintype.card L : ℝ) * Real.exp (-(lossRate * p a * p b / 24) * N) < 1 := by
  have he (a : L) : ∀ᶠ N : ℕ in atTop,
      N * (Fintype.card L : ℝ) * Real.exp (-(lossRate * p a * p b / 24) * N) < 1 := by
    have hd := div_pos (mul_pos (mul_pos lossRate_pos (hpos a)) (hpos b))
      (by norm_num : (0 : ℝ) < 24)
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hd).comp
      tendsto_natCast_atTop_atTop).const_mul (Fintype.card L : ℝ)
    simp only [Function.comp_def, Real.rpow_one, mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
    rw [mul_comm (N : ℝ), mul_assoc]
    exact hN
  exact eventually_atTop.1 (eventually_all.mpr he)

variable {I : Type*} [Fintype I] [CommGroup I] [DecidableEq I] [DecidableEq L]

def step (k : I) : Equiv.Perm I := Equiv.mulRight k

include hp hpos in
theorem choose_labels (b : L) (T : Finset I) (s : I → Finset I)
    (hs : ∀ k, k ≠ 1 → s k ⊆ T ∧ Fintype.card I ≤ 8 * (s k).card)
    (hbig : ∀ a : L, (Fintype.card I : ℝ) * Fintype.card L *
      Real.exp (-(lossRate * p a * p b / 24) * Fintype.card I) < 1) :
    ∃ x : I → L, (∀ i ∉ T, x i = b) ∧ ∀ k, k ≠ 1 → ∀ a : L,
      ∃ M : Finset I, M ⊆ s k ∧ p a * p b * Fintype.card I / 48 ≤ M.card ∧
        ∀ i ∈ M, x i = a ∧ x (i * k) = b := by
  classical
  have hmatch (k : I) : ∃ t : Finset I, k ≠ 1 →
      t ⊆ s k ∧ Disjoint t (t.map (step k).toEmbedding) ∧ Fintype.card I ≤ 24 * t.card := by
    by_cases hk : k = 1
    · exact ⟨∅,fun h ↦ (h hk).elim⟩
    have hn (i : I) : step k i ≠ i := by
      change i * k ≠ i
      exact fun h ↦ hk (mul_left_cancel (show i * k = i * 1 by rw [mul_one,h]))
    obtain ⟨t,ht,hd,hc⟩ := matching (step k) hn (s k)
    have h := (hs k hk).2
    exact ⟨t,fun _ ↦ ⟨ht,hd,by omega⟩⟩
  choose t ht using hmatch
  let r := (univ : Finset (I × L)).filter (fun i ↦ i.1 ≠ 1)
  let e (i : I × L) := step i.1
  let u (i : I × L) := t i.1
  let a (i : I × L) := i.2
  have hd (i : I × L) (hi : i ∈ r) : Disjoint (u i) ((u i).map (e i).toEmbedding) :=
    (ht _ (mem_filter.mp hi).2).2.1
  obtain ⟨l,_,hl⟩ := (univ : Finset L).exists_min_image p ⟨b,mem_univ _⟩
  have hsmall : (∑ i ∈ r, Real.exp (-lossRate * p (a i) * p b * (u i).card)) < 1 := by
    let B := Real.exp (-(lossRate * p l * p b / 24) * Fintype.card I)
    have hsum : (∑ _i ∈ r, B) < 1 := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : (r.card : ℝ) ≤ Fintype.card I * (Fintype.card L : ℝ) := by
        exact_mod_cast (card_le_univ r).trans_eq (Fintype.card_prod I L)
      exact (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans_lt (hbig l)
    refine lt_of_le_of_lt (sum_le_sum fun i hi ↦ ?_) hsum
    apply Real.exp_le_exp.mpr
    have hm : (Fintype.card I : ℝ) ≤ 24 * ((u i).card : ℝ) := by
      exact_mod_cast (ht i.1 (mem_filter.mp hi).2).2.2
    have hn := mul_le_mul_of_nonneg_left hm (mul_pos (mul_pos lossRate_pos (hpos l)) (hpos b)).le
    have hq := mul_le_mul_of_nonneg_right (hl (a i) (mem_univ _))
      (mul_nonneg (mul_pos lossRate_pos (hpos b)).le (Nat.cast_nonneg (α := ℝ) (u i).card))
    linarith
  obtain ⟨x,hx⟩ := simultaneous p hp (fun z ↦ (hpos z).le) r e u a (fun _ ↦ b) hd hsmall
  refine ⟨fun i ↦ if i ∈ T then x i else b, fun i hi ↦ ite_eq_right hi, ?_⟩
  intro k hk y
  have h := hx (k,y) (mem_filter.mpr ⟨mem_univ _,hk⟩)
  let M := (t k).filter fun i ↦ x i = y ∧ x (i*k) = b
  have hM : count (e (k,y)) (u (k,y)) (a (k,y)) b x = M.card := by
    unfold count
    simp only [hit,sum_boole]
    rfl
  refine ⟨M,(filter_subset _ _).trans (ht _ hk).1,?_,?_⟩
  · rw [hM] at h
    apply le_trans _ h
    have hm : (Fintype.card I : ℝ) ≤ 24 * ((t k).card : ℝ) := by
      exact_mod_cast (ht _ hk).2.2
    change _ ≤ p y * p b * (t k).card / 2
    linarith [mul_le_mul_of_nonneg_left hm (mul_pos (hpos y) (hpos b)).le]
  · intro i hi
    obtain ⟨hi',h₁,h₂⟩ := mem_filter.mp hi
    have hT := (hs _ hk).1 ((ht _ hk).1 hi')
    simp [hT,h₁,h₂]

end
end LightMixing.Labels
end

/-! ## LightMixing.GaussianEmpirical -/

/-! # Empirical laws on a finite layer -/

section

open MeasureTheory Filter Set
open scoped ENNReal

namespace LightMixing.Layer

noncomputable section

variable {I J K X Y : Type*} [Fintype I] [Fintype J] [Fintype K]
    [MeasurableSpace X] [MeasurableSpace Y]

def empirical (x : I → X) : Measure X :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

theorem empirical_apply (x : I → X) {A : Set X} (ha : MeasurableSet A) :
    empirical x A = (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  simp only [empirical, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ ha]
  rfl

instance [Nonempty I] (x : I → X) : IsProbabilityMeasure (empirical x) where
  measure_univ := by
    rw [empirical_apply x MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero (α := I))
      (ENNReal.natCast_ne_top _)]

theorem empirical_map (x : I → X) {f : X → Y} (hf : Measurable f) :
    (empirical x).map f = empirical (f ∘ x) := by
  classical
  ext A ha
  rw [Measure.map_apply hf ha, empirical_apply _ (hf ha), empirical_apply _ ha]
  congr 1

theorem empirical_equiv (x : I → X) (e : J ≃ I) :
    empirical x = empirical (x ∘ e) := by
  rw [empirical, empirical, Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun j ↦ rfl)).symm

theorem empirical_prod [Nonempty J] (x : I → X) :
    empirical (fun z : I × J ↦ x z.1) = empirical x := by
  ext A ha
  rw [empirical_apply _ ha, empirical_apply _ ha, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by right; exact ENNReal.natCast_ne_top _)
    (by left; exact ENNReal.natCast_ne_top _), mul_assoc,
    ENNReal.inv_mul_cancel_left (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

theorem empirical_integral [MeasurableSingletonClass X] (x : I → X) (f : X → ℝ) :
    (∫ y, f y ∂empirical x) = (∑ i, f (x i)) / Fintype.card I := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure
    (fun _ _ ↦ integrable_dirac (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_inv_mul]

theorem empirical_ae [MeasurableSingletonClass X] (x : I → X) {P : X → Prop}
    (h : ∀ i, P (x i)) : ∀ᵐ y ∂empirical x, P y := by
  have hr := (Set.finite_range x).measurableSet
  have hn : empirical x (range x)ᶜ = 0 := by
    rw [empirical_apply _ hr.compl]
    simp
  filter_upwards [show ∀ᵐ y ∂empirical x, y ∈ range x from ae_iff.mpr hn] with y hy
  obtain ⟨i,rfl⟩ := hy
  exact h i

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianTower -/

/-! # Compatible regular finite actions and their stationary limit -/

section

open MeasureTheory Filter Set

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

structure Stage (G : Type) [CommGroup G] where
  K : Subgroup G
  finite : Fintype K
  E : Finset G
  generate : Subgroup.closure (E : Set G) = K
  color : G → ℝ
  avoid : ∀ g ∈ E, ∀ x ∈ K, color x = 0 → color (x*g) ≠ 1

attribute [instance] Stage.finite

structure Step (A B : Stage G) (δ : G → ℝ) where
  I : Type
  fi : Fintype I
  ni : Nonempty I
  R : I → G
  equiv : A.K × I ≃ B.K
  spec : ∀ x i, (equiv (x,i) : G) = x.val * R i
  color : ∀ x ∈ A.K, ∀ i, B.color (x * R i) = A.color x
  mono : A.K ≤ B.K
  inc : A.E ⊆ B.E
  new : ∃ e ∈ B.E, e ∉ A.K
  patterns : ∀ g ∈ B.K, g ∉ A.K → ∀ e ∈ A.E, ∃ (u : I → G) (a : G),
    (∀ i, u i ∈ A.K ∧ ∃ j, g * R i = u i * R j) ∧
    (∃ s : Finset I, δ e * Fintype.card I ≤ s.card ∧ ∀ i ∈ s, u i = a) ∧
    (∃ s : Finset I, δ e * Fintype.card I ≤ s.card ∧ ∀ i ∈ s, u i = a * e)

attribute [instance] Step.fi Step.ni

structure Tower (G : Type) [CommGroup G] where
  A : ℕ → Stage G
  δ : G → ℝ
  pos : ∀ x, 0 < δ x
  step : ∀ n, Step (A n) (A (n+1)) δ
  zero : ∃ x ∈ (A 0).K, (A 0).color x = 0
  one : ∃ x ∈ (A 0).K, (A 0).color x = 1

namespace Tower

variable (T : Tower G)

theorem mono : Monotone (fun n ↦ (T.A n).K) :=
  monotone_nat_of_le_succ fun n ↦ (T.step n).mono

def domain : Subgroup G where
  carrier := {g | ∃ n, g ∈ (T.A n).K}
  one_mem' := ⟨0,Subgroup.one_mem _⟩
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max m n, Subgroup.mul_mem _ (T.mono (le_max_right m n) hn)
      (T.mono (le_max_left m n) hm)⟩
  inv_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n,Subgroup.inv_mem _ hn⟩

def fits (n : ℕ) (s : Finset T.domain) : Prop := ∀ i ∈ s, (i : G) ∈ (T.A n).K

theorem eventual_mem (i : T.domain) : ∀ᶠ n in atTop, (i : G) ∈ (T.A n).K := by
  obtain ⟨n,hn⟩ := i.property
  exact (eventually_ge_atTop n).mono fun _ h ↦ T.mono h hn

theorem eventual_fits (s : Finset T.domain) : ∀ᶠ n in atTop, T.fits n s :=
  (eventually_all_finset s).mpr fun i _ ↦ T.eventual_mem i

def code (n : ℕ) (x : (T.A n).K) (i : T.domain) := (T.A n).color (x.val * i.val)

def law (n : ℕ) (s : Finset T.domain) :=
  empirical (s.restrict (π := fun _ ↦ ℝ) ∘ T.code n)

theorem law_step {n : ℕ} {s : Finset T.domain} (h : T.fits n s) :
    T.law (n+1) s = T.law n s := by
  let t := T.step n
  unfold law
  rw [empirical_equiv _ t.equiv, ← empirical_prod (J := t.I) (s.restrict ∘ T.code n)]
  congr 1
  funext z i
  change (T.A (n+1)).color ((t.equiv z).val * i.val.val) =
    (T.A n).color (z.1.val * i.val.val)
  rw [show (t.equiv z).val = _ from t.spec z.1 z.2, mul_right_comm]
  exact t.color _ (Subgroup.mul_mem _ z.1.property (h i i.property)) z.2

theorem law_eq {n m : ℕ} {s : Finset T.domain} (h : T.fits n s) (hm : n ≤ m) :
    T.law m s = T.law n s := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [T.law_step (n := m) (s := s) (fun i hi ↦ T.mono hm (h i hi)), ih]

theorem exists_limit :
    ∃ μ : Measure (T.domain → ℝ), IsProbabilityMeasure μ ∧
      ∀ n s, T.fits n s → μ.map (s.restrict (π := fun _ ↦ ℝ)) = T.law n s := by
  classical
  choose N hN using fun s ↦ (T.eventual_fits s).exists
  let family (s : Finset T.domain) := T.law (N s) s
  have hf : ∀ s, IsProbabilityMeasure (family s) := fun s ↦ by unfold family law; infer_instance
  have he (s : Finset T.domain) (n : ℕ) (h : T.fits n s) : family s = T.law n s :=
    (T.law_eq (hN s) (le_max_left _ n)).symm.trans (T.law_eq h (le_max_right (N s) _))
  have hp : IsProjectiveMeasureFamily (α := fun _ : T.domain ↦ ℝ) family := by
    intro s t hts
    rw [he t (N s) (fun i hi ↦ hN s _ (hts hi)), he s _ (hN s)]
    unfold law
    rw [empirical_map _ (Finset.measurable_restrict₂ (X := fun _ ↦ ℝ) hts)]
    rfl
  obtain ⟨μ,hμ⟩ := Gaussian.exists_real_projective_limit family hp
  exact ⟨μ,hμ.isProbabilityMeasure,fun n s h ↦ (hμ s).trans (he s n h)⟩

def μ := T.exists_limit.choose

instance prob : IsProbabilityMeasure T.μ := T.exists_limit.choose_spec.1

theorem projection (n : ℕ) (s : Finset T.domain) (h : T.fits n s) :
    T.μ.map (s.restrict (π := fun _ ↦ ℝ)) = T.law n s :=
  T.exists_limit.choose_spec.2 n s h

end Tower
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianControls -/

/-! # A fixed positive label weight for every old generator -/

section

open MeasureTheory Filter Set
open scoped ENNReal

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

structure Rates (G : Type) where
  p : G → ℝ
  pos : ∀ x, 0 < p x
  small : ∀ s : Finset G, ∑ i ∈ s, p i ≤ 1/2

theorem rates_exist (G : Type) [Countable G] : Nonempty (Rates G) := by
  obtain ⟨p,hp,hs⟩ := ENNReal.exists_pos_sum_of_countable'
    (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) G
  have hf : (∑' i, p i) ≠ ∞ := (hs.trans_le le_top).ne
  have hft (i : G) : p i ≠ ∞ := ne_top_of_le_ne_top hf (ENNReal.le_tsum i)
  refine ⟨fun i ↦ (p i).toReal, fun i ↦ ENNReal.toReal_pos (hp i).ne' (hft i), ?_⟩
  intro s
  have h := ENNReal.toReal_mono (by finiteness : (1/2 : ℝ≥0∞) ≠ ∞)
    ((ENNReal.sum_le_tsum (f := p) s).trans hs.le)
  simpa only [ENNReal.toReal_sum (fun i _ ↦ hft i), ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] using h

def Rates.δ (P : Rates G) (e : G) := P.p e / 96

omit [CommGroup G] in
theorem Rates.pos_δ (P : Rates G) (e : G) : 0 < P.δ e := div_pos (P.pos _) (by norm_num)

namespace Stage

variable (A : Stage G) (P : Rates G)

def allowed (x : G) : Prop := x = 1 ∨ x ∈ A.E ∨ x⁻¹ ∈ A.E

def good : Prop := ∀ g ∈ A.E, ∀ x ∈ A.K, A.color x = 1 → A.color (x*g) ≠ 0

theorem gen_mem {g : G} (hg : g ∈ A.E) : g ∈ A.K := by
  rw [← A.generate]
  exact Subgroup.subset_closure hg

theorem allowed_mem {g : G} (hg : A.allowed g) : g ∈ A.K := by
  rcases hg with rfl|h|h
  · exact Subgroup.one_mem _
  · exact A.gen_mem h
  · exact (Subgroup.inv_mem_iff _).mp (A.gen_mem h)

theorem allowed_avoid (ha : A.good) {g x : G} (hg : A.allowed g) (hx : x ∈ A.K) :
    (A.color x = 0 → A.color (x*g) ≠ 1) ∧ (A.color x = 1 → A.color (x*g) ≠ 0) := by
  have hy := Subgroup.mul_mem A.K hx (A.allowed_mem hg)
  rcases hg with rfl|h|h
  · simp only [mul_one]; constructor <;> intro he <;> simp [he]
  · exact ⟨A.avoid _ h _ hx,ha _ h _ hx⟩
  · constructor
    · intro he he'
      apply ha _ h _ hy he'
      rwa [mul_inv_cancel_right]
    · intro he he'
      apply A.avoid _ h _ hy he'
      rwa [mul_inv_cancel_right]

abbrev Label := Option A.E

def mass : A.Label → ℝ
  | none => 1 - ∑ i ∈ A.E, P.p i
  | some e => P.p e

theorem mass_none : 1/2 ≤ A.mass P none := by
  rw [mass]
  linarith [P.small A.E]

theorem mass_pos (l : A.Label) : 0 < A.mass P l := by
  cases l with
  | none => exact lt_of_lt_of_le (by norm_num) (A.mass_none P)
  | some e => exact P.pos e

theorem mass_sum : ∑ l, A.mass P l = 1 := by
  rw [Fintype.sum_option]
  simp only [mass]
  rw [Finset.sum_coe_sort A.E P.p]
  ring

def letter : A.Label → G
  | none => 1
  | some e => e.val

theorem letter_allowed (l : A.Label) : A.allowed (A.letter l) := by
  cases l with
  | none => exact Or.inl rfl
  | some e => exact Or.inr (Or.inl e.property)

theorem letter_mem (l : A.Label) : A.letter l ∈ A.K := A.allowed_mem (A.letter_allowed l)

theorem mass_le (e : A.E) (l : A.Label) (hl : l = none ∨ l = some e) :
    P.p e ≤ A.mass P l := by
  rcases hl with rfl|rfl
  · have he := P.small {e.val}
    simpa using (he.trans (A.mass_none P))
  · exact le_rfl

end Stage
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianBlock -/

/-! # Relabeling a finite regular extension -/

section

open Set

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

/-- A block before the old-prefix labels have been chosen. The sets C k
select indices with a common carry for each nonidentity translation. -/
structure Block (A : Stage G) where
  I : Type
  fi : Fintype I
  gi : CommGroup I
  K : Subgroup G
  F : Finset G
  E : Finset G
  gen : Subgroup.closure (E : Set G) = K
  mono : A.K ≤ K
  inc : A.E ⊆ E
  old_or_new : ∀ g ∈ E, g ∈ A.E ∨ g ∈ F
  new : ∃ g ∈ E, g ∉ A.K
  s : I → G
  equiv : A.K × I ≃ K
  spec : ∀ x i, (equiv (x,i)).val = x.val * s i
  T : Finset I
  C : I → Finset I
  size : ∀ k, k ≠ 1 → C k ⊆ T ∧ Fintype.card I ≤ 8 * (C k).card
  carry : ∀ g ∈ K, g ∉ A.K → ∃ k, k ≠ 1 ∧ ∃ (u : I → G) (a : G),
    (∀ i, u i ∈ A.K ∧ g * s i = u i * s (i*k)) ∧ (∀ i ∈ C k, u i = a)
  move : ∀ g ∈ F, ∀ i, ∃ j a, g * s i = a * s j ∧
    ((a = 1 ∧ (i ∉ T ∨ j ∉ T)) ∨ (A.allowed a ∧ i ∉ T ∧ j ∉ T))

attribute [instance] Block.fi Block.gi

namespace Block

variable {A : Stage G} (B : Block A) (l : B.I → A.Label)

def tag (i : B.I) : A.K := ⟨A.letter (l i),A.letter_mem _⟩

def relabel : Equiv.Perm (A.K × B.I) where
  toFun z := (z.1 * B.tag l z.2,z.2)
  invFun z := (z.1 / B.tag l z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp

def lift : A.K × B.I ≃ B.K := (B.relabel l).trans B.equiv

def R (i : B.I) := A.letter (l i) * B.s i

theorem lift_spec (x : A.K) (i : B.I) : (B.lift l (x,i)).val = x.val * B.R l i := by
  change (B.equiv (x * B.tag l i,i)).val = _
  rw [B.spec, Subgroup.coe_mul, mul_assoc]
  rfl

open Classical in
def paint (x : G) : ℝ :=
  if hx : x ∈ B.K then A.color ((B.lift l).symm ⟨x,hx⟩).1.val else 0

theorem paint_spec (x : G) (hx : x ∈ A.K) (i : B.I) :
    B.paint l (x * B.R l i) = A.color x := by
  rw [← show (B.lift l (⟨x,hx⟩,i)).val = _ from B.lift_spec l ⟨x,hx⟩ i]
  simp [paint]

theorem move_spec (g a : G) (i j : B.I) (he : g * B.s i = a * B.s j) :
    g * B.R l i = a * A.letter (l i) / A.letter (l j) * B.R l j := by
  rw [R,R,mul_left_comm g, he, ← mul_assoc (_ / _), div_mul_cancel _ _]
  ac_rfl

variable (hl : ∀ i ∉ B.T, l i = none)

include hl in
theorem allowed_motion {g : G} (hg : g ∈ B.E) (i : B.I) :
    ∃ j a, g * B.R l i = a * B.R l j ∧ A.allowed a := by
  rcases B.old_or_new _ hg with h|h
  · exact ⟨i,g,rfl,Or.inr (Or.inl h)⟩
  obtain ⟨j,a,he,ha⟩ := B.move _ h i
  refine ⟨j,_,B.move_spec l g a i j he,?_⟩
  rcases ha with ⟨rfl,hi|hj⟩ | ⟨ha,hi,hj⟩
  · rw [hl i hi, Stage.letter, one_mul, one_div]
    rcases A.letter_allowed (l j) with h|h|h
    · exact Or.inl (by rw [h,inv_one])
    · exact Or.inr (Or.inr (by rwa [inv_inv]))
    · exact Or.inr (Or.inl h)
  · rw [hl j hj, Stage.letter, one_mul, div_one]
    exact A.letter_allowed _
  · rw [hl i hi,hl j hj,Stage.letter,mul_one,div_one]
    exact ha

include hl in
theorem paint_avoid (ha : A.good) {g x : G} (hg : g ∈ B.E) (hx : x ∈ B.K) :
    (B.paint l x = 0 → B.paint l (x*g) ≠ 1) ∧ (B.paint l x = 1 → B.paint l (x*g) ≠ 0) := by
  obtain ⟨⟨z,i⟩,hi⟩ := (B.lift l).surjective ⟨x,hx⟩
  have he : x = z.val * B.R l i := (congrArg Subtype.val hi).symm.trans (B.lift_spec l _ _)
  obtain ⟨j,a,hmove,ha'⟩ := B.allowed_motion l hl hg i
  rw [he,B.paint_spec l _ z.property,mul_right_comm, mul_comm z.val g, mul_assoc,
    mul_comm z.val (B.R l i), ← mul_assoc, hmove]
  rw [show a * B.R l j * z.val = z.val * a * B.R l j by ac_rfl,
    B.paint_spec l _ (Subgroup.mul_mem _ z.property (A.allowed_mem ha'))]
  exact A.allowed_avoid ha ha' z.property

end Block
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianChacon -/

/-! # Theorem B for transformations -/

section

open MeasureTheory Mixing

namespace LightMixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable

/-- Theorem B, negative answer for transformations. The group written
multiplicatively here is the additive group of integers. This also handles
the empty family of ultrafilters. -/
theorem theoremB_no_family (F : Set (Ultrafilter (Multiplicative ℤ))) :
    ¬ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
      (T : Mixing.System (Multiplicative ℤ) Y), T.IsLightlyMixing ↔ T.IsUMixing F :=
  no_family_of_example chaconTowerSystem chacon_mild chacon_not_light F

/-- A single pair of standard probability actions separates the two notions
for all possible families at once. -/
theorem theoremB_same_mixing :
    ∃ Y : Mixing.System (Multiplicative ℤ) (Multiplicative ℤ × ℕ → ℝ),
      Y.IsLightlyMixing ∧ ¬ chaconTowerSystem.IsLightlyMixing ∧
      ∀ F : Set (Ultrafilter (Multiplicative ℤ)), Y.IsUMixing F ↔ chaconTowerSystem.IsUMixing F := by
  obtain ⟨Y, hF, hL⟩ := theorem3_3_standard chaconTowerSystem
  exact ⟨Y, hL.mpr chacon_mild, chacon_not_light, hF⟩

end LightMixing
end

/-! ## LightMixing.GaussianInductionFilter -/

/-! # Coinduction and free idempotents -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing.Coinduction

variable {G H : Type*} [CommGroup G] [CommGroup H] (j : H →* G)

theorem map_mul_filter (p q : Ultrafilter H) :
    (p*q).map j = p.map j * q.map j := by
  apply Ultrafilter.coe_injective
  ext A
  change (∀ᶠ x in (p : Filter H), ∀ᶠ y in (q : Filter H), j (x*y) ∈ A) ↔
    (∀ᶠ x in (p : Filter H), ∀ᶠ y in (q : Filter H), j x * j y ∈ A)
  simp only [map_mul]

theorem comap_idempotent (hj : Function.Injective j) {p : Ultrafilter G}
    (hp : p ∈ freeIdempotentUltrafilters G) (h : range j ∈ p) :
    ∃ q ∈ freeIdempotentUltrafilters H, q.map j = p := by
  let q := p.comap hj h
  have he : q.map j = p := by
    apply Ultrafilter.coe_injective
    exact Filter.map_comap_of_mem h
  refine ⟨q, ⟨?_, ?_⟩, he⟩
  · change (q : Filter H) ≤ cofinite
    intro s hs
    have ht : (j '' sᶜ)ᶜ ∈ (p : Filter G) :=
      hp.1 (show (j '' sᶜ)ᶜ ∈ (cofinite : Filter G) from
        mem_cofinite.mpr (by simpa using (mem_cofinite.mp hs).image j))
    refine mem_comap.mpr ⟨_,ht,?_⟩
    intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩
  · apply Ultrafilter.coe_injective
    apply Filter.map_injective hj
    change ((q*q).map j : Filter G) = (q.map j : Filter G)
    rw [map_mul_filter, he, hp.2]

/-- An idempotent outside the subgroup avoids every individual coset. -/
theorem escape {p : Ultrafilter G} (hp : p ∈ freeIdempotentUltrafilters G)
    (h : range j ∉ p) (a : G ⧸ j.range) :
    ∀ᶠ g in (p : Filter G), QuotientGroup.mk' j.range g ≠ a := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  have hm : ∀ᶠ g in ((p*p : Ultrafilter G) : Filter G),
      QuotientGroup.mk' j.range g = a*a := by
    rw [Ultrafilter.eventually_mul]
    exact he.mono fun x hx ↦ he.mono fun y hy ↦ by rw [map_mul,hx,hy]
  rw [hp.2] at hm
  obtain ⟨x,hx,hx'⟩ := (he.and hm).exists
  have ha : a = 1 := mul_right_cancel (show a*a = 1*a by rw [one_mul, ← hx', hx])
  apply h
  exact he.mono fun g hg ↦ (QuotientGroup.eq_one_iff g).mp (hg.trans ha)

end LightMixing.Coinduction
end

/-! ## LightMixing.GaussianInduction -/

/-! # The coinduced action on a product of probability spaces -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal

namespace LightMixing.Coinduction

noncomputable section

variable {G H X : Type*} [CommGroup G] [CommGroup H] [MeasurableSpace X]
    (j : H →* G) (hj : Function.Injective j) (S : Mixing.System H X)

abbrev Q := G ⧸ j.range

abbrev proj : G →* Q j := QuotientGroup.mk' j.range

def rep (i : Q j) : G := (QuotientGroup.mk'_surjective j.range i).choose

theorem rep_spec (i : Q j) : proj j (rep j i) = i :=
  (QuotientGroup.mk'_surjective j.range i).choose_spec

theorem proj_j (x : H) : proj j (j x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩

theorem exists_cocycle (g : G) (i : Q j) :
    ∃ z, j z = g * rep j i / rep j (i * proj j g) := by
  change g * rep j i / rep j (i * proj j g) ∈ j.range
  rw [← QuotientGroup.eq_one_iff]
  change proj j _ = 1
  rw [map_div, map_mul, rep_spec, rep_spec, mul_comm, div_self']

def c (g : G) (i : Q j) := (exists_cocycle j g i).choose

theorem c_spec (g : G) (i : Q j) : j (c j g i) = g * rep j i / rep j (i * proj j g) :=
  (exists_cocycle j g i).choose_spec

include hj in
theorem c_j (x : H) (i : Q j) : c j (j x) i = x := by
  apply hj
  rw [c_spec, proj_j, mul_one, mul_div_cancel_right]

include hj in
theorem c_mul (g k : G) (i : Q j) :
    c j (g*k) i = c j g i * c j k (i * proj j g) := by
  apply hj
  rw [map_mul, c_spec, c_spec, c_spec, map_mul, ← mul_assoc i]
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_assoc _ k, mul_div_cancel_right]
  ac_rfl

def move (g : G) (x : Q j → X) (i : Q j) := S.act (c j g i) (x (i * proj j g))

theorem measurable_move (g : G) : Measurable (move j S g) :=
  Measurable.of_eval fun i ↦
    (S.preserves (c j g i)).measurable.comp (measurable_pi_apply (i * proj j g))

include hj in
theorem move_j (x : H) (y : Q j → X) (i : Q j) : move j S (j x) y i = S.act x (y i) := by
  rw [move, c_j j hj, proj_j, mul_one]

def moveEmb (g : G) : Q j ↪ Q j := ⟨fun i ↦ i * proj j g, fun _ _ h ↦ mul_right_cancel h⟩

def moveBox (g : G) (A : Q j → Set X) (i : Q j) :=
  S.act (c j g (i / proj j g)) ⁻¹' A (i / proj j g)

theorem box_preimage (g : G) (s : Finset (Q j)) (A : Q j → Set X) :
    move j S g ⁻¹' Set.pi s A = Set.pi (s.map (moveEmb j g)) (moveBox j S g A) := by
  ext x
  constructor
  · intro h i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    change S.act (c j g (k * proj j g / proj j g)) (x (k * proj j g)) ∈ A (k * proj j g / proj j g)
    rw [mul_div_cancel_right]
    exact h k hk
  · intro h i hi
    have he := h _ (Finset.mem_map_of_mem (moveEmb j g) hi)
    change S.act (c j g (i * proj j g / proj j g)) (x (i * proj j g)) ∈
      A (i * proj j g / proj j g) at he
    rw [mul_div_cancel_right] at he
    exact he

abbrev product := Measure.infinitePi (fun _ : Q j ↦ S.measure)

theorem measure_move (g : G) : MeasurePreserving (move j S g) (product j S) (product j S) := by
  refine ⟨measurable_move j S g, Measure.eq_infinitePi _ ?_⟩
  intro s A hA
  rw [Measure.map_apply (measurable_move j S g)
    (.pi s.countable_toSet (fun i _ ↦ hA i)), box_preimage,
    Measure.infinitePi_pi _ (t := moveBox j S g A)
      (fun i _ ↦ (S.preserves _).measurable (hA _)), Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  intro i _
  change S.measure (S.act (c j g (i * proj j g / proj j g)) ⁻¹'
    A (i * proj j g / proj j g)) = S.measure (A i)
  rw [mul_div_cancel_right]
  exact (S.preserves _).measure_preimage (hA _).nullMeasurableSet

def induced : Mixing.System G (Q j → X) where
  measure := product j S
  probability := inferInstance
  act := move j S
  act_one := by
    funext x i
    have he := move_j j hj S 1 x i
    rw [map_one, S.act_one] at he
    exact he
  act_mul g k := by
    funext x i
    simp only [move, Function.comp_apply, c_mul j hj, S.act_mul, map_mul, mul_assoc]
  preserves := measure_move j S

end
end LightMixing.Coinduction
end

/-! ## LightMixing.GaussianInductionMild -/

/-! # Mild mixing and non-light mixing under coinduction -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal

namespace LightMixing.Coinduction

noncomputable section

variable {G H X I : Type*} [CommGroup G] [CommGroup H] [MeasurableSpace X]

private theorem enlarge {s t : Finset I} (hst : s ⊆ t)
    (A : I → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ B : I → Set X, (∀ i, MeasurableSet (B i)) ∧ Set.pi s A = Set.pi t B := by
  classical
  refine ⟨fun i ↦ if i ∈ s then A i else univ, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hA i
    · exact .univ
  · ext f
    constructor
    · intro hf i _
      dsimp only
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      simpa only [ite_eq_left (show i ∈ s from hi)] using hf i (hst hi)

theorem box_independent (μ : Measure X) [IsProbabilityMeasure μ]
    {s t : Finset I} (hd : Disjoint s t) (A B : I → Set X)
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    let ν := Measure.infinitePi (fun _ : I ↦ μ)
    ν.real (Set.pi s A ∩ Set.pi t B) = ν.real (Set.pi s A) * ν.real (Set.pi t B) := by
  classical
  intro ν
  let C (i : I) := if i ∈ s then A i else B i
  have hc (i : I) : MeasurableSet (C i) := by unfold C; split <;> simp [ha, hb]
  have hs (i : I) (hi : i ∈ s) : C i = A i := ite_eq_left hi
  have ht (i : I) (hi : i ∈ t) : C i = B i :=
    ite_eq_right (fun h ↦ Finset.disjoint_left.mp hd h hi)
  have h1 : Set.pi s C = Set.pi s A := by
    ext x
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hs i hi]
  have h2 : Set.pi t C = Set.pi t B := by
    ext x
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [ht i hi]
  rw [← h1, ← h2, ← Set.union_pi, ← Finset.coe_union]
  simp only [ν, Measure.real, Measure.infinitePi_pi _ (fun i _ ↦ hc i),
    Finset.prod_union hd, ENNReal.toReal_mul]

variable (j : H →* G) (hj : Function.Injective j) (S : Mixing.System H X)

theorem box_diagonal (x : H) (s : Finset (Q j)) (A B : Q j → Set X)
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    (induced j hj S).measure.real (Set.pi s A ∩ (induced j hj S).act (j x) ⁻¹' Set.pi s B) =
      ∏ i ∈ s, S.measure.real (A i ∩ S.act x ⁻¹' B i) := by
  have he : (induced j hj S).act (j x) ⁻¹' Set.pi s B =
      Set.pi s (fun i ↦ S.act x ⁻¹' B i) := by
    ext y
    change (∀ i ∈ (s : Set (Q j)), move j S (j x) y i ∈ B i) ↔ _
    simp only [move_j j hj]
    rfl
  rw [he, ← Set.pi_inter_distrib]
  change ((product j S) _).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ ↦ (ha i).inter ((S.preserves x).measurable (hb i))),
    ENNReal.toReal_prod]
  rfl

theorem box_value (s : Finset (Q j)) (A : Q j → Set X)
    (ha : ∀ i, MeasurableSet (A i)) :
    (induced j hj S).measure.real (Set.pi s A) =
      ∏ i ∈ s, S.measure.real (A i) := by
  change ((product j S) (Set.pi s A)).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ ↦ ha i), ENNReal.toReal_prod]
  rfl

theorem escape_box {p : Ultrafilter G} (hp : p ∈ freeIdempotentUltrafilters G)
    (h : range j ∉ p) (s t : Finset (Q j)) :
    ∀ᶠ g in (p : Filter G), Disjoint s (t.map (moveEmb j g)) := by
  have ht : ∀ᶠ g in (p : Filter G), ∀ a ∈ s, ∀ b ∈ t, proj j g ≠ b⁻¹ * a :=
    (eventually_all_finset s).mpr fun a _ ↦ (eventually_all_finset t).mpr fun b _ ↦
      escape j hp h _
  filter_upwards [ht] with g hg
  refine Finset.disjoint_left.mpr ?_
  intro i hi hi'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hi'
  exact hg _ hi b hb (by change proj j g = b⁻¹ * (b * proj j g); simp)

theorem induced_mild [Countable G] [Countable H] (hm : IsMildlyMixing S.koopmanZeroRep) :
    IsMildlyMixing (induced j hj S).koopmanZeroRep := by
  classical
  rw [isMildlyMixing_iff_isUMixing_freeIdempotents] at hm ⊢
  have ht := S.isUMixing_iff_events _ |>.mp hm
  apply ((induced j hj S).isUMixing_iff_events _).mpr
  intro p hp
  refine mixing_on_pi_system _ p _ (generateFrom_squareCylinders (α := fun _ : Q j ↦ X)).symm
    (isPiSystem_squareCylinders (fun _ _ hU _ hV _ ↦ MeasurableSet.inter hU hV)
      (fun _ ↦ MeasurableSet.univ)) ?_
  rintro _ ⟨s,A,hA,rfl⟩ _ ⟨t,B,hB,rfl⟩
  have ha (i) := hA i (mem_univ _)
  have hb (i) := hB i (mem_univ _)
  by_cases h : range j ∈ p
  · obtain ⟨q,hq,rfl⟩ := comap_idempotent j hj hp h
    obtain ⟨C,hC,hAC⟩ := enlarge (Finset.subset_union_left (s₁ := s) (s₂ := t)) A ha
    obtain ⟨D,hD,hBD⟩ := enlarge (Finset.subset_union_right (s₁ := s) (s₂ := t)) B hb
    rw [hAC, hBD, box_value _ _ _ _ _ hC, box_value _ _ _ _ _ hD, ← Finset.prod_mul_distrib,
      Ultrafilter.coe_map, tendsto_map'_iff]
    exact (tendsto_finsetProd _ (fun i _ ↦ ht q hq _ _ (hC i) (hD i))).congr
      (fun x ↦ (box_diagonal j hj S x _ _ _ hC hD).symm)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [escape_box j hp h s t] with g hg
    have he := (measure_move j S g).measure_preimage
      (MeasurableSet.pi t.countable_toSet (fun i _ ↦ hb i)).nullMeasurableSet
    change (product j S).real (Set.pi s A) * (product j S).real (Set.pi t B) =
      (product j S).real (Set.pi s A ∩ move j S g ⁻¹' Set.pi t B)
    rw [box_preimage] at he ⊢
    rw [box_independent S.measure hg A (moveBox j S g B) ha
      (fun i ↦ (S.preserves _).measurable (hb _))]
    simp only [Measure.real, he]

theorem light_restrict (hl : (induced j hj S).IsLightlyMixing) : S.IsLightlyMixing := by
  let π : (Q j → X) → X := fun y ↦ y 1
  have hπ : MeasurePreserving π (induced j hj S).measure S.measure :=
    measurePreserving_eval_infinitePi (fun _ : Q j ↦ S.measure) 1
  intro A B ha hb hA hB
  obtain ⟨r,hr,he⟩ := hl _ _ (hπ.measurable ha) (hπ.measurable hb)
    (hA.trans_eq (hπ.measure_preimage ha.nullMeasurableSet).symm)
    (hB.trans_eq (hπ.measure_preimage hb.nullMeasurableSet).symm)
  refine ⟨r,hr,?_⟩
  filter_upwards [hj.tendsto_cofinite.eventually he] with x hx
  have heq : π ⁻¹' A ∩ (induced j hj S).act (j x) ⁻¹' (π ⁻¹' B) =
      π ⁻¹' (A ∩ S.act x ⁻¹' B) := by
    ext y
    change (y 1 ∈ A ∧ move j S (j x) y 1 ∈ B) ↔ (y 1 ∈ A ∧ S.act x (y 1) ∈ B)
    rw [move_j j hj]
  rw [heq, Measure.real, hπ.measure_preimage
    (ha.inter ((S.preserves x).measurable hb)).nullMeasurableSet] at hx
  exact hx

end
end LightMixing.Coinduction
end

/-! ## LightMixing.GaussianAppendix -/

/-! # Appendix. Mild mixing without light mixing

Coinduction works for any subgroup. The exact zero-correlation conclusion
follows by trimming one event over a summable family of errors indexed by
the finite sets of times to be avoided.
-/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal

namespace LightMixing

variable {G : Type*} [CommGroup G] [Countable G]

theorem disjoint_times_of_not_light {X : Type*} [MeasurableSpace X]
    (S : Mixing.System G X) (hl : ¬ S.IsLightlyMixing) :
    ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ 0 < S.measure A ∧ 0 < S.measure B ∧
      Set.Infinite {g : G | S.measure (A ∩ S.act g ⁻¹' B) = 0} := by
  classical
  unfold Mixing.System.IsLightlyMixing Mixing.System.LightAt at hl
  push Not at hl
  obtain ⟨A,B,hA,hB,ha,hb,h⟩ := hl
  obtain ⟨ε,hε,hsmall⟩ := ENNReal.exists_pos_sum_of_countable' ha.ne' (Finset G)
  have hchoose (F : Finset G) : ∃ g, g ∉ F ∧ S.measure (A ∩ S.act g ⁻¹' B) ≤ ε F := by
    have hft : ε F ≠ ∞ := ((ENNReal.le_tsum F).trans_lt
      (hsmall.trans_le le_top)).ne
    have hn := h (ε F).toReal (ENNReal.toReal_pos (hε F).ne' hft)
    obtain ⟨g,hg,hg'⟩ := (hn.and_eventually F.eventually_cofinite_notMem).exists
    exact ⟨g,hg', (ENNReal.toReal_le_toReal (measure_ne_top _ _) hft).mp hg.le⟩
  choose g havoid hm using hchoose
  let D := ⋃ F, A ∩ S.act (g F) ⁻¹' B
  have hd : MeasurableSet D := MeasurableSet.iUnion fun F ↦
    hA.inter ((S.preserves (g F)).measurable hB)
  have hlt : S.measure D < S.measure A :=
    (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum hm).trans_lt hsmall)
  have hp : 0 < S.measure (A \ D) := by
    rw [measure_sdiff (iUnion_subset fun _ ↦ inter_subset_left) hd.nullMeasurableSet
      (measure_ne_top _ _)]
    exact tsub_pos_of_lt hlt
  refine ⟨A \ D, B, hA.diff hd, hB, hp, hb, ?_⟩
  intro hf
  let F := hf.toFinset
  apply havoid F
  apply hf.mem_toFinset.mpr
  change S.measure ((A \ D) ∩ S.act (g F) ⁻¹' B) = 0
  have he : (A \ D) ∩ S.act (g F) ⁻¹' B = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact hx.1.2 (mem_iUnion.mpr ⟨F,hx.1.1,hx.2⟩)
  rw [he, measure_empty]

/-- A mildly mixing but non-lightly mixing action exists on a standard
Borel space. -/
def HasMildExample (G : Type*) [CommGroup G] : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
    (S : Mixing.System G X), IsMildlyMixing S.koopmanZeroRep ∧ ¬ S.IsLightlyMixing

section Countable

variable {G H : Type} [CommGroup G] [CommGroup H] [Countable G] [Countable H]

theorem HasMildExample.coinduce (j : H →* G) (hj : Function.Injective j)
    (he : HasMildExample H) : HasMildExample G := by
  obtain ⟨X,m,hX,S,hm,hl⟩ := he
  have : Countable (Coinduction.Q j) :=
    (QuotientGroup.mk'_surjective j.range).countable
  exact ⟨Coinduction.Q j → X, inferInstance, inferInstance, Coinduction.induced j hj S,
    Coinduction.induced_mild j hj S hm, mt (Coinduction.light_restrict j hj S) hl⟩

theorem HasMildExample.disjoint_times (he : HasMildExample G) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (S : Mixing.System G X), IsMildlyMixing S.koopmanZeroRep ∧
        ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧
          0 < S.measure A ∧ 0 < S.measure B ∧
          Set.Infinite {g : G | S.measure (A ∩ S.act g ⁻¹' B) = 0} := by
  obtain ⟨X,m,hX,S,hm,hl⟩ := he
  exact ⟨X,m,hX,S,hm,disjoint_times_of_not_light S hl⟩

theorem HasMildExample.no_family (he : HasMildExample G) (F : Set (Ultrafilter G)) :
    ¬ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (T : Mixing.System G Y),
      T.IsLightlyMixing ↔ T.IsUMixing F := by
  obtain ⟨X,_,_,S,hm,hl⟩ := he
  exact no_family_of_example S hm hl F

local instance : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem chacon_example : HasMildExample (Multiplicative ℤ) :=
  ⟨ChaconOdometer × Bool, inferInstance, inferInstance, chaconTowerSystem,
    chacon_mild, chacon_not_light⟩

/-- The appendix for all countable abelian groups with an element of infinite order. -/
theorem example_of_infinite_order (x : G) (hx : orderOf x = 0) : HasMildExample G := by
  let j : Multiplicative ℤ →* G := {
    toFun := fun n ↦ x ^ n.toAdd
    map_one' := zpow_zero x
    map_mul' := fun m n ↦ zpow_add _ m.toAdd n.toAdd }
  refine chacon_example.coinduce j ?_
  intro m n he
  have hd : (orderOf x : ℤ) ∣ m.toAdd - n.toAdd :=
    orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
  rw [hx, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hd
  exact Multiplicative.toAdd.injective hd

end Countable
end LightMixing
end

/-! ## LightMixing.GaussianLayer -/

/-! # The finite-layer return estimate and the mild mixing criterion -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology InnerProductSpace

namespace LightMixing.Layer

noncomputable section

variable {G X I V : Type*} [CommGroup G] [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def loss (U : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (g : G) := ‖U g v - v‖ ^ 2

theorem shift_loss (U : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (a e : G) :
    loss U v e ≤ 2 * (loss U v a + loss U v (a * e)) := by
  have hn : ‖U e v - v‖ ≤ ‖U (a*e) v - v‖ + ‖U a v - v‖ := by
    rw [← (U a).norm_map (U e v - v), map_sub, map_mul]
    change ‖U a (U e v) - U a v‖ ≤ ‖U a (U e v) - v‖ + ‖U a v - v‖
    simpa only [dist_eq_norm] using dist_triangle_right (U a (U e v)) (U a v) v
  unfold loss
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2,
    sq_nonneg (‖U (a*e) v - v‖ - ‖U a v - v‖)]

omit [CommGroup G] in
/-- A lower bound on an occupation count gives the same weighted bound
for any nonnegative observable of a translation. -/
theorem count_bound (s : Finset I) (u : I → G) (a : G) (f : G → ℝ)
    (hf : ∀ g, 0 ≤ f g) (c : ℝ)
    (hs : ∃ t : Finset I, t ⊆ s ∧ c ≤ t.card ∧ ∀ i ∈ t, u i = a) :
    c * f a ≤ ∑ i ∈ s, f (u i) := by
  obtain ⟨t,ht,hc,he⟩ := hs
  calc
    _ ≤ t.card * f a := mul_le_mul_of_nonneg_right hc (hf _)
    _ = ∑ _i ∈ t, f a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ t, f (u i) := Finset.sum_congr rfl fun i hi ↦ by rw [he i hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ hf _)

/-- Two separated translations in the layer force a definite displacement
in the prescribed old generator direction. -/
theorem pattern_bound (U : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (g a e : G)
    (s : Finset I) (hs : s.Nonempty) (u : I → G) (c : ℝ) (hc : 0 ≤ c)
    (hl : (s.card : ℝ) * loss U v g = ∑ i ∈ s, loss U v (u i))
    (ha : ∃ t : Finset I, t ⊆ s ∧ c * s.card ≤ t.card ∧ ∀ i ∈ t, u i = a)
    (hb : ∃ t : Finset I, t ⊆ s ∧ c * s.card ≤ t.card ∧ ∀ i ∈ t, u i = a * e) :
    c / 4 * loss U v e ≤ loss U v g := by
  have hnn (k : G) : 0 ≤ loss U v k := sq_nonneg _
  have h₁ := count_bound s u a (loss U v) hnn _ ha
  have h₂ := count_bound s u (a*e) (loss U v) hnn _ hb
  rw [← hl] at h₁ h₂
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left (shift_loss U v a e) (mul_nonneg hc hp.le)]

variable (S : Mixing.System G X)

def limitingLoss (p : Ultrafilter G) (v : Lp ℂ 2 S.measure) :=
  ‖v‖ ^ 2 - 2 * (⟪v, ultrafilterOperator S.koopmanRep p v⟫_ℂ).re + ‖v‖ ^ 2

theorem tendsto_loss (p : Ultrafilter G) (v : Lp ℂ 2 S.measure) :
    Tendsto (loss S.koopmanRep v) (p : Filter G) (𝓝 (limitingLoss S p v)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_ultrafilterOperator_coeff S.koopmanRep p v v)
  refine Tendsto.congr (fun g ↦ ?_)
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h)).add tendsto_const_nhds)
  rw [loss, norm_sub_sq (𝕜 := ℂ), (S.koopmanRep g).norm_map, inner_re_symm]
  rfl

/-- An inequality on finite-prefix tests extends to a rigid vector by
weak convergence of the coefficients and density. -/
theorem fixed_of_loss {D : Set (Lp ℂ 2 S.measure)} (hd : Dense D)
    {e : G} {c : ℝ} (hc : 0 < c)
    (hb : ∀ v ∈ D, ∀ᶠ g in cofinite, c * loss S.koopmanRep v e ≤ loss S.koopmanRep v g)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G) (v : meanZero S.measure)
    (hv : ultrafilterOperator S.koopmanZeroRep p v = v) :
    S.koopmanZeroRep e v = v := by
  have hall : ∀ w : Lp ℂ 2 S.measure, c * loss S.koopmanRep w e ≤ limitingLoss S p w := by
    have he : IsClosed {w : Lp ℂ 2 S.measure | c * loss S.koopmanRep w e ≤ limitingLoss S p w} :=
      isClosed_le (by unfold loss; fun_prop) (by unfold limitingLoss; fun_prop)
    intro w
    exact closure_minimal (fun u hu ↦ ge_of_tendsto (tendsto_loss S p u)
      ((hb u hu).filter_mono hp)) he (hd w)
  have ht : Tendsto (fun g ↦ S.koopmanRep g v.val) (p : Filter G) (𝓝 v.val) :=
    (continuous_subtype_val.tendsto v).comp (tendsto_orbit_of_ultrafilter_fixed _ p v hv)
  have hzero : limitingLoss S p v.val = 0 := by
    apply tendsto_nhds_unique (tendsto_loss S p v.val)
    unfold loss
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((ht.sub_const v.val).norm.pow 2)
  have hle := hall v.val
  rw [hzero] at hle
  have hz := nonpos_of_mul_nonpos_right hle hc
  have hnorm : ‖S.koopmanRep e v.val - v.val‖ ^ 2 = 0 := le_antisymm hz (sq_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

theorem mild_from_loss {D : Set (Lp ℂ 2 S.measure)} (hd : Dense D) (W : Set G)
    (hw : Subgroup.closure W = ⊤)
    (hb : ∀ e ∈ W, ∃ c : ℝ, 0 < c ∧
      ∀ v ∈ D, ∀ᶠ g in cofinite, c * loss S.koopmanRep v e ≤ loss S.koopmanRep v g)
    (ha : ∀ v ∈ D, ∃ s : Finset G, s.Nonempty ∧ ∃ b : ℂ,
      ∑ g ∈ s, S.koopmanRep g v = b • constantOne S.measure) :
    IsMildlyMixing S.koopmanZeroRep := by
  rintro f ⟨g,hg,hf⟩
  obtain ⟨p,hp,he⟩ := exists_freeIdempotent_fixed_of_rigidAlong S.koopmanZeroRep g hg f hf
  have hfix (x : G) : S.koopmanZeroRep x f = f := by
    have hm : x ∈ Subgroup.closure W := by rw [hw]; exact Subgroup.mem_top _
    induction hm using Subgroup.closure_induction with
    | mem e he' =>
      obtain ⟨c,hc,hb'⟩ := hb e he'
      exact fixed_of_loss S hd hc hb' hp.1 f he
    | one => rw [map_one]; rfl
    | mul a b _ _ ha hb =>
      rw [map_mul]
      change S.koopmanZeroRep a (S.koopmanZeroRep b f) = f
      rw [hb,ha]
    | inv a _ ha =>
      apply (S.koopmanZeroRep a).injective
      change (S.koopmanZeroRep a * S.koopmanZeroRep a⁻¹) f = _
      rw [← map_mul, mul_inv_cancel, map_one, ha]
      rfl
  have hzero (v) (hv : v ∈ D) : ⟪v, f.val⟫_ℂ = 0 := by
    obtain ⟨s,hs,b,hb⟩ := ha v hv
    have hc (i : G) : ⟪S.koopmanRep i v, f.val⟫_ℂ = ⟪v,f.val⟫_ℂ := by
      have hfi : S.koopmanRep i f.val = f.val := congrArg Subtype.val (hfix i)
      exact (congrArg (fun x ↦ ⟪S.koopmanRep i v, x⟫_ℂ) hfi.symm).trans
        ((S.koopmanRep i).inner_map_map v f.val)
    have h₁ : ⟪∑ i ∈ s, S.koopmanRep i v, f.val⟫_ℂ = 0 := by
      rw [hb, inner_smul_left, inner_constantOne_left,
        (mem_meanZero_iff_integral _ _).mp f.property, mul_zero]
    simp only [sum_inner, hc, Finset.sum_const, nsmul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (by exact_mod_cast Finset.card_ne_zero.mpr hs)
  have hc : IsClosed {v | ⟪v,f.val⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have heq : ⟪f.val,f.val⟫_ℂ = 0 :=
    closure_minimal (fun v hv ↦ hzero v hv) hc (hd f.val)
  exact Subtype.ext (inner_self_eq_zero.mp heq)

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianStationary -/

/-! # The stationary process built from compatible finite layers -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Layer

noncomputable section

variable {I Y : Type*}

def Reads (s : Finset I) (f : (I → ℝ) → Y) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

namespace Tower

variable {G : Type} [CommGroup G] (T : Tower G)

theorem finite_map [MeasurableSpace Y] {s : Finset T.domain} {f : (T.domain → ℝ) → Y}
    (hf : Measurable f) (hr : Reads s f) {n : ℕ} (hn : T.fits n s) :
    T.μ.map f = empirical (f ∘ T.code n) := by
  classical
  let pad (x : s → ℝ) (i : T.domain) := if h : i ∈ s then x ⟨i,h⟩ else 0
  have hm : Measurable pad := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ s
    · simp only [pad, dite_eq_left h]
      exact measurable_pi_apply _
    · simp [pad,h]
  let r := s.restrict (π := fun _ ↦ ℝ)
  have he : f ∘ pad ∘ r = f := by
    funext x
    exact hr _ _ (fun i hi ↦ by simp [pad,r,hi])
  have h := congrArg (fun m : Measure (s → ℝ) ↦ m.map (f ∘ pad)) (T.projection n s hn)
  change (T.μ.map r).map (f ∘ pad) = (empirical (r ∘ T.code n)).map (f ∘ pad) at h
  rw [Measure.map_map (hf.comp hm) s.measurable_restrict, empirical_map _ (hf.comp hm)] at h
  change T.μ.map (f ∘ pad ∘ r) = empirical ((f ∘ pad ∘ r) ∘ T.code n) at h
  rwa [he] at h

def shift (g : T.domain) (x : T.domain → ℝ) (i : T.domain) := x (i*g)

theorem shift_meas (g : T.domain) : Measurable (T.shift g) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i*g)

def shifted (g : T.domain) (s : Finset T.domain) := s.map (Equiv.mulRight g).toEmbedding

theorem shift_reads (g : T.domain) {s : Finset T.domain} {f : (T.domain → ℝ) → Y}
    (h : Reads s f) : Reads (T.shifted g s) (f ∘ T.shift g) := by
  intro x y he
  exact h _ _ fun i hi ↦ he _ (Finset.mem_map_of_mem _ hi)

theorem shift_fits (g : T.domain) {s : Finset T.domain} {n : ℕ} (h : T.fits n s)
    (hg : g.val ∈ (T.A n).K) : T.fits n (T.shifted g s) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact Subgroup.mul_mem _ (h i hi) hg

theorem shift_code {n : ℕ} (g : T.domain) (hg : g.val ∈ (T.A n).K)
    (x : (T.A n).K) : T.shift g (T.code n x) = T.code n (x * ⟨g.val,hg⟩) := by
  funext i
  change (T.A n).color (x.val * (i.val * g.val)) = (T.A n).color (x.val * g.val * i.val)
  rw [mul_comm i.val, mul_assoc]

theorem shift_preserves (g : T.domain) : MeasurePreserving (T.shift g) T.μ T.μ := by
  refine ⟨T.shift_meas g,?_⟩
  let P (s : Finset T.domain) := T.μ.map (s.restrict (π := fun _ ↦ ℝ))
  have : ∀ s, IsFiniteMeasure (P s) := fun _ ↦ by unfold P; infer_instance
  refine IsProjectiveLimit.unique (α := fun _ : T.domain ↦ ℝ) (P := P) ?_ (fun _ ↦ rfl)
  intro s
  obtain ⟨n,hn,hg⟩ := ((T.eventual_fits s).and (T.eventual_mem g)).exists
  have hr : Reads s (s.restrict (π := fun _ ↦ ℝ)) := fun _ _ h ↦ funext fun i ↦ h i i.property
  rw [Measure.map_map s.measurable_restrict (T.shift_meas g),
    T.finite_map (s.measurable_restrict.comp (T.shift_meas g)) (T.shift_reads g hr)
      (T.shift_fits g hn hg)]
  unfold P
  rw [T.projection n s hn, law, empirical_equiv (s.restrict ∘ T.code n) (Equiv.mulRight (⟨g.val,hg⟩ : (T.A n).K))]
  congr 1
  funext x
  simp only [Function.comp_apply, T.shift_code g hg, Equiv.coe_mulRight]

def system : Mixing.System T.domain (T.domain → ℝ) where
  measure := T.μ
  probability := inferInstance
  act := T.shift
  act_one := by funext x i; simp [shift]
  act_mul g h := by funext x i; simp [shift, mul_assoc]
  preserves := T.shift_preserves

end Tower
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianDensity -/

/-! # Density of finite-coordinate tests in the Hilbert space of the process -/

section

open MeasureTheory Filter Set Mixing
open scoped InnerProductSpace

namespace LightMixing.Layer

noncomputable section

variable {I : Type*} (μ : Measure (I → ℝ))

def tests : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {v | ∃ (s : Finset I) (f : (I → ℝ) → ℂ), Measurable f ∧ Reads s f ∧
    (v : (I → ℝ) → ℂ) =ᵐ[μ] f}
  zero_mem' := ⟨∅,fun _ ↦ 0,measurable_const,fun _ _ _ ↦ rfl,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    classical
    rintro v w ⟨s,f,hf,hs,he⟩ ⟨t,g,hg,ht,he'⟩
    refine ⟨s ∪ t, f + g, hf.add hg, ?_, (Lp.coeFn_add v w).trans (he.add he')⟩
    intro x y h
    rw [Pi.add_apply, Pi.add_apply, hs x y (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
  smul_mem' := by
    rintro a v ⟨s,f,hf,hs,he⟩
    refine ⟨s,fun x ↦ a * f x, measurable_const.mul hf,?_,?_⟩
    · intro x y h; exact congrArg (a * ·) (hs x y h)
    · filter_upwards [Lp.coeFn_smul a v, he] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]

theorem tests_dense [IsProbabilityMeasure μ] :
    Dense (↑(tests μ) : Set (Lp ℂ 2 μ)) := by
  classical
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro v hv
  have hi := (Lp.memLp v).integrable (by norm_num)
  have hz (A : Set (I → ℝ)) (ha : MeasurableSet A) (s : Finset I)
      (hr : Reads s (A.indicator (fun _ ↦ (1 : ℂ)))) : (∫ x in A, v x ∂μ) = 0 := by
    rw [← L2.inner_indicatorConstLp_one ha (measure_ne_top _ _) v]
    apply Submodule.inner_right_of_mem_orthogonal _ hv
    exact ⟨s, _, measurable_const.indicator ha, hr, indicatorConstLp_coeFn⟩
  have hall : (∫ x, v x ∂μ) = 0 := by
    rw [← setIntegral_univ]
    exact hz _ .univ ∅ (fun _ _ _ ↦ by simp)
  apply Lp.ext
  refine EventuallyEq.trans (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero v
    (by norm_num) (by norm_num) (fun _ _ _ ↦ hi.integrableOn) ?_) (Lp.coeFn_zero _ _ _).symm
  suffices hm : ∀ A, MeasurableSet A → (∫ x in A, v x ∂μ) = 0 from fun A ha _ ↦ hm A ha
  refine MeasurableSpace.induction_on_inter (generateFrom_measurableCylinders
    (α := fun _ : I ↦ ℝ)).symm isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_
  · intro A ha
    obtain ⟨s,B,hb,rfl⟩ := (mem_measurableCylinders _).mp ha
    apply hz _ hb.cylinder s
    intro x y he
    have hxy : s.restrict (π := fun _ ↦ ℝ) x = s.restrict y :=
      funext fun i ↦ he i i.property
    simp [indicator, cylinder, hxy]
  · intro A ha ih
    rw [setIntegral_compl ha hi, hall, ih, sub_zero]
  · intro f hdis hf ih
    rw [integral_iUnion hf hdis hi.integrableOn]
    simp [ih]

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianEstimate -/

/-! # Reduction of displacement to a finite layer -/

section

open MeasureTheory Filter Set Mixing
open scoped InnerProductSpace

namespace LightMixing.Layer.Tower

noncomputable section

variable {G : Type} [CommGroup G] (T : Tower G)

def embed (n : ℕ) : (T.A n).K ↪ T.domain where
  toFun x := ⟨x.val, n, x.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : T.domain ↦ x.val) h)

def translate (g : T.domain) (f : (T.domain → ℝ) → ℂ) (x : T.domain → ℝ) :=
  ‖f (T.shift g x) - f x‖ ^ 2

variable {s : Finset T.domain} {f : (T.domain → ℝ) → ℂ} {v : Lp ℂ 2 T.μ}

theorem koop_ae (g : T.domain) (he : (v : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f) :
    (T.system.koopmanRep g v : Lp ℂ 2 T.μ) =ᵐ[T.μ] f ∘ T.shift g :=
  (Lp.coeFn_compMeasurePreserving _ (T.shift_preserves g)).trans
    ((T.shift_preserves g).quasiMeasurePreserving.ae_eq_comp he)

theorem loss_integral (g : T.domain) (he : (v : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f) :
    loss T.system.koopmanRep v g = ∫ x, T.translate g f x ∂T.μ := by
  let w : Lp ℂ 2 T.μ := T.system.koopmanRep g v
  change ‖w - v‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (w-v) (w-v)
  rw [← integral_re hi]
  apply integral_congr_ae
  have hw : (w : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f ∘ T.shift g := T.koop_ae g he
  filter_upwards [Lp.coeFn_sub w v, hw, he] with x hx hw' hv'
  rw [hx, Pi.sub_apply, hw', hv', inner_self_eq_norm_sq]
  rfl

theorem loss_sum (g : T.domain) (hf : Measurable f) (hr : Reads s f)
    (he : (v : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f)
    {n : ℕ} (hn : T.fits n s) (hg : g.val ∈ (T.A n).K) :
    loss T.system.koopmanRep v g =
      (∑ x, T.translate g f (T.code n x)) / Fintype.card (T.A n).K := by
  classical
  have hm : Measurable (T.translate g f) :=
    (((hf.comp (T.shift_meas g)).sub hf).norm).pow_const _
  have hd : Reads (T.shifted g s ∪ s) (T.translate g f) := by
    intro x y he'
    have h₁ := T.shift_reads g hr x y (fun i hi ↦ he' i (Finset.mem_union_left _ hi))
    have h₂ := hr x y (fun i hi ↦ he' i (Finset.mem_union_right _ hi))
    simp only [Function.comp_apply] at h₁
    rw [translate,translate,h₁,h₂]
  have hfit : T.fits n (T.shifted g s ∪ s) := fun i hi ↦
    (Finset.mem_union.mp hi).elim (T.shift_fits g hn hg i) (hn i)
  rw [T.loss_integral g he]
  have ht := integral_map hm.aemeasurable
    (measurable_id.aestronglyMeasurable (μ := T.μ.map (T.translate g f)))
  rw [T.finite_map hm hd hfit, empirical_integral] at ht
  exact ht.symm

theorem code_step {n : ℕ} (hn : T.fits n s) (hr : Reads s f) (x : (T.A n).K)
    (i : (T.step n).I) :
    f (T.code (n+1) ((T.step n).equiv (x,i))) = f (T.code n x) := by
  apply hr
  intro j hj
  rw [code,code,(T.step n).spec,mul_right_comm]
  exact (T.step n).color _ (Subgroup.mul_mem _ x.property (hn j hj)) _

theorem shifted_code_step {n : ℕ} (hn : T.fits n s) (hr : Reads s f) (x : (T.A n).K)
    (g : T.domain) (i : (T.step n).I) (u : (T.A n).K)
    (hu : ∃ j, g.val * (T.step n).R i = u.val * (T.step n).R j) :
    f (T.shift g (T.code (n+1) ((T.step n).equiv (x,i)))) =
      f (T.shift (T.embed n u) (T.code n x)) := by
  obtain ⟨k,hk⟩ := hu
  apply hr
  intro j hj
  change (T.A (n+1)).color (((T.step n).equiv (x,i)).val * (j.val * g.val)) =
    (T.A n).color (x.val * (j.val * u.val))
  rw [(T.step n).spec]
  have he : x.val * (T.step n).R i * (j.val * g.val) =
      x.val * (j.val * u.val) * (T.step n).R k := by
    calc
      _ = x.val * j.val * (g.val * (T.step n).R i) := by ac_rfl
      _ = _ := by rw [hk]; ac_rfl
  rw [he]
  exact (T.step n).color _ (Subgroup.mul_mem _ x.property
    (Subgroup.mul_mem _ (hn j hj) u.property)) _

end
end LightMixing.Layer.Tower
end

/-! ## LightMixing.GaussianAverage -/

/-! # Transitivity of the finite prefixes and the displacement identity -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Layer.Tower

noncomputable section

variable {G : Type} [CommGroup G] (T : Tower G)
    {s : Finset T.domain} {f : (T.domain → ℝ) → ℂ} {v : Lp ℂ 2 T.μ}

theorem sum_constant (hf : Measurable f) (hr : Reads s f)
    {n : ℕ} (hn : T.fits n s) :
    ∀ᵐ x ∂T.μ, (∑ i : (T.A n).K, f (T.shift (T.embed n i) x)) =
      ∑ i, f (T.code n i) := by
  classical
  let F (x : T.domain → ℝ) := ∑ i : (T.A n).K, f (T.shift (T.embed n i) x)
  let r := Finset.univ.biUnion (fun i : (T.A n).K ↦ T.shifted (T.embed n i) s)
  have hm : Measurable F := Finset.measurable_fun_sum _ (fun i _ ↦ hf.comp (T.shift_meas _))
  have hd : Reads r F := by
    intro x y he
    apply Finset.sum_congr rfl
    intro i hi
    exact T.shift_reads (T.embed n i) hr x y
      (fun j hj ↦ he j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩))
  have hfit : T.fits n r := by
    intro j hj
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
    exact T.shift_fits (T.embed n i) hn i.property _ hi
  apply ae_of_ae_map (p := fun z ↦ z = ∑ i, f (T.code n i)) hm.aemeasurable
  rw [T.finite_map hm hd hfit]
  apply empirical_ae
  intro i
  refine Fintype.sum_equiv (Equiv.mulLeft i) _ _ ?_
  intro j
  rw [T.shift_code (T.embed n j) j.property]
  rfl

theorem test_average (v : Lp ℂ 2 T.μ) (hv : v ∈ tests T.μ) :
    ∃ r : Finset T.domain, r.Nonempty ∧ ∃ b : ℂ,
      ∑ g ∈ r, T.system.koopmanRep g v = b • constantOne T.μ := by
  obtain ⟨s,f,hf,hr,he⟩ := hv
  obtain ⟨n,hn⟩ := (T.eventual_fits s).exists
  let b := ∑ i, f (T.code n i)
  refine ⟨Finset.univ.map (T.embed n), Finset.univ_nonempty.map, b, ?_⟩
  rw [Finset.sum_map]
  apply Lp.ext
  let U (i : (T.A n).K) : Lp ℂ 2 T.μ := T.system.koopmanRep (T.embed n i) v
  have h₀ : (constantOne T.μ : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] fun _ ↦ (1 : ℂ) :=
    Lp.coeFn_const 2 T.μ (1 : ℂ)
  have h₁ : ∀ᵐ x ∂T.μ, ∀ i, U i x = f (T.shift (T.embed n i) x) :=
    ae_all_iff.mpr fun i ↦ T.koop_ae (T.embed n i) he
  change (∑ i, U i : Lp ℂ 2 T.μ) =ᵐ[T.μ] (b • constantOne T.μ : Lp ℂ 2 T.μ)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ U, h₀, h₁,
    Lp.coeFn_smul b (constantOne T.μ),T.sum_constant hf hr hn] with x hx hx₀ hx₁ hx₂ hx₃
  rw [hx, hx₂, Pi.smul_apply, hx₀, smul_eq_mul, mul_one]
  exact (Finset.sum_congr rfl fun i _ ↦ hx₁ i).trans hx₃

theorem next_loss (g : T.domain) (hf : Measurable f) (hr : Reads s f)
    (he : (v : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f)
    {n : ℕ} (hn : T.fits n s) (hg : g.val ∈ (T.A (n+1)).K)
    (u : (T.step n).I → (T.A n).K)
    (hu : ∀ i, ∃ j, g.val * (T.step n).R i = (u i).val * (T.step n).R j) :
    (Fintype.card (T.step n).I : ℝ) * loss T.system.koopmanRep v g =
      ∑ i, loss T.system.koopmanRep v (T.embed n (u i)) := by
  have hh : T.fits (n+1) s := fun i hi ↦ (T.step n).mono (hn i hi)
  have h₁ := T.loss_sum g hf hr he hh hg
  let D (x : (T.A (n+1)).K) := T.translate g f (T.code (n+1) x)
  have h₂ : (∑ x, D x) = ∑ i, ∑ x,
      T.translate (T.embed n (u i)) f (T.code n x) := by
    rw [← Equiv.sum_comp (T.step n).equiv D, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun x _ ↦ ?_))
    simp only [D, translate]
    rw [T.code_step hn hr, T.shifted_code_step hn hr x g i (u i) (hu i)]
  have h₃ (i) := T.loss_sum (T.embed n (u i)) hf hr he hn (u i).property
  change loss _ _ _ = (∑ x, D x) / _ at h₁
  rw [h₁,h₂, ← Fintype.card_congr (T.step n).equiv, Fintype.card_prod, Nat.cast_mul]
  simp_rw [h₃]
  rw [← Finset.sum_div]
  have hp : (Fintype.card (T.step n).I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end
end LightMixing.Layer.Tower
end

/-! ## LightMixing.GaussianTowerMild -/

/-! # Mild mixing of a tower with the prescribed layer patterns -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Layer.Tower

noncomputable section

variable {G : Type} [CommGroup G] (T : Tower G)

def generators : Set T.domain := {i | ∃ n, i.val ∈ (T.A n).E}

theorem gen_mem {x : G} {n : ℕ} (h : x ∈ (T.A n).E) : x ∈ (T.A n).K := by
  rw [← (T.A n).generate]
  exact Subgroup.subset_closure h

theorem generates : Subgroup.closure T.generators = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n,hn⟩ := x.property
  have h : (T.A n).K ≤ (Subgroup.closure T.generators).map T.domain.subtype := by
    rw [← (T.A n).generate]
    apply (Subgroup.closure_le _).mpr
    intro y hy
    let i : T.domain := ⟨y,n,T.gen_mem hy⟩
    exact ⟨i,Subgroup.subset_closure (show i ∈ T.generators from ⟨n,hy⟩),rfl⟩
  obtain ⟨z,hz,hzx⟩ := h hn
  have heq : z = x := Subtype.ext hzx
  exact heq ▸ hz

theorem generators_infinite : T.generators.Infinite := by
  classical
  intro h
  obtain ⟨n,hn⟩ := (T.eventual_fits h.toFinset).exists
  obtain ⟨e,he,hne⟩ := (T.step n).new
  let i : T.domain := ⟨e,n+1,T.gen_mem he⟩
  exact hne (hn i (h.mem_toFinset.mpr ⟨n+1,he⟩))

theorem eventually_layer (N : ℕ) :
    ∀ᶠ g in (cofinite : Filter T.domain), ∃ n, N ≤ n ∧
      g.val ∈ (T.A (n+1)).K ∧ g.val ∉ (T.A n).K := by
  classical
  filter_upwards [(finite_range (T.embed N)).eventually_cofinite_notMem] with g hg
  have h₀ : g.val ∉ (T.A N).K := fun h ↦ hg ⟨⟨g.val,h⟩,rfl⟩
  have he : ∃ n, g.val ∈ (T.A n).K := g.property
  have h₁ := Nat.find_spec he
  have h₂ : N < Nat.find he := lt_of_not_ge (fun h ↦ h₀ (T.mono h h₁))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by omega)
  rw [hn] at h₁
  exact ⟨n,by omega,h₁,Nat.find_min he (show n < Nat.find he by omega)⟩

theorem layer_loss {v : Lp ℂ 2 T.μ} {s : Finset T.domain} {f : (T.domain → ℝ) → ℂ}
    (hf : Measurable f) (hr : Reads s f) (he : (v : (T.domain → ℝ) → ℂ) =ᵐ[T.μ] f)
    {n : ℕ} (hn : T.fits n s) {e g : T.domain} (he' : e.val ∈ (T.A n).E)
    (hg : g.val ∈ (T.A (n+1)).K) (hg' : g.val ∉ (T.A n).K) :
    T.δ e.val / 4 * loss T.system.koopmanRep v e ≤ loss T.system.koopmanRep v g := by
  obtain ⟨u,a,hu,⟨A,hA,hA'⟩,⟨B,hB,hB'⟩⟩ := (T.step n).patterns g.val hg hg' e.val he'
  have hp : 0 < T.δ e.val * Fintype.card (T.step n).I :=
    mul_pos (T.pos _) (by exact_mod_cast Fintype.card_pos)
  have ha : a ∈ (T.A n).K := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by exact_mod_cast hp.trans_le hA)
    exact (hA' i hi) ▸ (hu i).1
  let a' := T.embed n ⟨a,ha⟩
  let w (i : (T.step n).I) : (T.A n).K := ⟨u i,(hu i).1⟩
  apply pattern_bound T.system.koopmanRep v g a' e Finset.univ Finset.univ_nonempty
    (fun i ↦ T.embed n (w i)) _ (T.pos _).le
  · rw [Finset.card_univ]
    exact T.next_loss g hf hr he hn hg w (fun i ↦ (hu i).2)
  · rw [Finset.card_univ]
    exact ⟨A,Finset.subset_univ _,hA,fun i hi ↦ Subtype.ext (hA' i hi)⟩
  · rw [Finset.card_univ]
    exact ⟨B,Finset.subset_univ _,hB,fun i hi ↦ Subtype.ext (hB' i hi)⟩

theorem mild : IsMildlyMixing T.system.koopmanZeroRep := by
  refine mild_from_loss T.system (tests_dense T.μ) T.generators T.generates ?_ T.test_average
  rintro e ⟨m,hm⟩
  refine ⟨T.δ e.val / 4, div_pos (T.pos _) (by norm_num), ?_⟩
  rintro v ⟨s,f,hf,hr,he⟩
  obtain ⟨N,hN,hmN⟩ := ((T.eventual_fits s).and (eventually_ge_atTop m)).exists
  have hinc : Monotone (fun n ↦ (T.A n).E) :=
    monotone_nat_of_le_succ fun n ↦ (T.step n).inc
  filter_upwards [T.eventually_layer N] with g hg
  obtain ⟨n,hn,hg,hg'⟩ := hg
  exact T.layer_loss hf hr he (fun i hi ↦ T.mono hn (hN i hi))
    (hinc (hmN.trans hn) hm) hg hg'

end
end LightMixing.Layer.Tower
end

/-! ## LightMixing.GaussianTowerExample -/

/-! # The failure of light mixing for the finite-layer construction -/

section

open MeasureTheory Filter Set Mixing
open scoped ENNReal

namespace LightMixing.Layer.Tower

noncomputable section

variable {G : Type} [CommGroup G] (T : Tower G)

def event (a : ℝ) : Set (T.domain → ℝ) := {x | x 1 = a}

theorem event_meas (a : ℝ) : MeasurableSet (T.event a) :=
  measurableSet_eq_fun (measurable_pi_apply 1) measurable_const

theorem event_pos (a : ℝ) (ha : ∃ y ∈ (T.A 0).K, (T.A 0).color y = a) :
    0 < T.μ (T.event a) := by
  classical
  obtain ⟨y,hy,he⟩ := ha
  let f : (T.domain → ℝ) → ℝ := fun x ↦ x 1
  have hm : Measurable f := measurable_pi_apply 1
  have hr : Reads {1} f := fun _ _ h ↦ h _ (Finset.mem_singleton_self _)
  have hs : T.fits 0 {1} := by intro i hi; simp only [Finset.mem_singleton] at hi; simp [hi]
  change 0 < T.μ (f ⁻¹' {a})
  rw [← Measure.map_apply hm (measurableSet_singleton _), T.finite_map hm hr hs,
    empirical_apply _ (measurableSet_singleton _)]
  apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  refine ne_of_gt <| lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i ↦
    ({a} : Set ℝ).indicator (fun _ ↦ (1:ℝ≥0∞)) (f (T.code 0 i)))
    (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨y,hy⟩ : (T.A 0).K)))
  simp [f,code,he]

theorem event_zero (e : T.domain) (he : e ∈ T.generators) :
    T.μ (T.event 0 ∩ T.shift e ⁻¹' T.event 1) = 0 := by
  classical
  obtain ⟨n,hn⟩ := he
  let f : (T.domain → ℝ) → ℝ × ℝ := fun x ↦ (x 1,x e)
  have hm : Measurable f := (measurable_pi_apply 1).prodMk (measurable_pi_apply e)
  have hr : Reads {1,e} f := fun _ _ h ↦ Prod.ext (h 1 (by simp)) (h e (by simp))
  have hs : T.fits n {1,e} := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Subgroup.one_mem _
    · exact T.gen_mem hn
  have ha : ∀ᵐ x ∂T.μ, f x ≠ (0,1) := by
    apply ae_of_ae_map (p := fun z ↦ z ≠ (0,1)) hm.aemeasurable
    rw [T.finite_map hm hr hs]
    apply empirical_ae
    intro i
    simp only [Function.comp_apply,f,code,OneMemClass.coe_one,mul_one,ne_eq,Prod.mk.injEq]
    exact fun h ↦ (T.A n).avoid _ hn i.val i.property h.1 h.2
  have hnull : ∀ᵐ x ∂T.μ, x ∉ T.event 0 ∩ T.shift e ⁻¹' T.event 1 := by
    filter_upwards [ha] with x hx
    intro h
    apply hx
    exact Prod.ext h.1 (by simpa [event,shift] using h.2)
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull

theorem not_light : ¬ T.system.IsLightlyMixing := by
  intro h
  obtain ⟨c,hc,he⟩ := h _ _ (T.event_meas 0) (T.event_meas 1)
    (T.event_pos 0 T.zero) (T.event_pos 1 T.one)
  obtain ⟨g,hg,hg'⟩ := ((frequently_cofinite_mem_iff_infinite.mpr T.generators_infinite).and_eventually he).exists
  change c ≤ T.μ.real (T.event 0 ∩ T.shift g ⁻¹' T.event 1) at hg'
  rw [Measure.real, T.event_zero g hg, ENNReal.toReal_zero] at hg'
  exact hc.not_ge hg'

include T in
theorem hasMildExample [Countable G] : HasMildExample G := by
  have h : HasMildExample T.domain :=
    ⟨T.domain → ℝ, inferInstance, inferInstance, T.system, T.mild, T.not_light⟩
  exact h.coinduce T.domain.subtype Subtype.val_injective

end
end LightMixing.Layer.Tower
end

/-! ## LightMixing.GaussianBlockStep -/

/-! # Producing a tower from arbitrarily large blocks -/

section

open Set

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

namespace Block

variable {A : Stage G} (B : Block A) (l : B.I → A.Label)
  (hl : ∀ i ∉ B.T, l i = none) (ha : A.good)

def extend : Stage G where
  K := B.K
  finite := Fintype.ofEquiv _ (B.lift l)
  E := B.E
  generate := B.gen
  color := B.paint l
  avoid := fun _ hg _ hx ↦ (B.paint_avoid l hl ha hg hx).1

theorem extend_good : (B.extend l hl ha).good :=
  fun _ hg _ hx ↦ (B.paint_avoid l hl ha hg hx).2

theorem realize (P : Rates G) (A : Stage G) (ha : A.good) :
    ∃ N : ℕ, ∀ B : Block A, N ≤ Fintype.card B.I →
      ∃ (l : B.I → A.Label) (hl : ∀ i ∉ B.T, l i = none),
        Nonempty (Step A (B.extend l hl ha) P.δ) := by
  classical
  obtain ⟨N,h⟩ := Labels.small_tail (A.mass P) (A.mass_pos P) none
  refine ⟨N,?_⟩
  intro B hN
  obtain ⟨l,hl,hp⟩ := Labels.choose_labels (A.mass P) (A.mass_sum P) (A.mass_pos P)
    none B.T B.C B.size (h _ hN)
  refine ⟨l,hl,⟨B.I,inferInstance,inferInstance,B.R l,B.lift l,B.lift_spec l,
    B.paint_spec l,B.mono,B.inc,B.new,?_⟩⟩
  intro g hg hng e he
  obtain ⟨k,hk,u,a,hs,hu⟩ := B.carry g hg hng
  let v (i : B.I) := u i * A.letter (l i) / A.letter (l (i*k))
  refine ⟨v,a,?_,?_⟩
  · intro i
    exact ⟨A.K.div_mem (A.K.mul_mem (hs i).1 (A.letter_mem _)) (A.letter_mem _),
      i*k,B.move_spec l g _ _ _ (hs i).2⟩
  have pair (b : A.Label) (hb : b = none ∨ b = some ⟨e,he⟩) :
      ∃ s : Finset B.I, P.δ e * Fintype.card B.I ≤ s.card ∧
        ∀ i ∈ s, v i = a * A.letter b := by
    obtain ⟨s,hc,hsz,heq⟩ := hp k hk b
    refine ⟨s,le_trans ?_ hsz,?_⟩
    · have hmass : P.p e * (1/2) ≤ A.mass P b * A.mass P none :=
        mul_le_mul (A.mass_le P ⟨e,he⟩ b hb) (A.mass_none P) (by norm_num) (A.mass_pos P _).le
      have := mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg (α := ℝ) (Fintype.card B.I))
      unfold Rates.δ
      linarith
    · intro i hi
      simp only [v, hu i (hc hi), (heq i hi).1, (heq i hi).2, Stage.letter, div_one]
  exact ⟨by simpa only [Stage.letter, mul_one] using pair none (.inl rfl),
    pair (some ⟨e,he⟩) (.inr rfl)⟩

end Block

theorem of_blocks [Countable G] (A₀ : Stage G) (ha : A₀.good)
    (hzero : ∃ x ∈ A₀.K, A₀.color x = 0) (hone : ∃ x ∈ A₀.K, A₀.color x = 1)
    (h : ∀ A : Stage G, ∀ N : ℕ, ∃ B : Block A, N ≤ Fintype.card B.I) :
    HasMildExample G := by
  obtain ⟨P⟩ := rates_exist G
  let S := {A : Stage G // A.good}
  have hex (A : S) : Nonempty ((B : S) × Step A.val B.val P.δ) := by
    obtain ⟨N,hN⟩ := Block.realize P A.val A.property
    obtain ⟨B,hB⟩ := h A.val N
    obtain ⟨l,hl,⟨st⟩⟩ := hN B hB
    exact ⟨⟨⟨_,B.extend_good l hl A.property⟩,st⟩⟩
  let f (A : S) := Classical.choice (hex A)
  let a : ℕ → S := Nat.rec ⟨A₀,ha⟩ fun _ b ↦ (f b).1
  let T : Tower G := ⟨fun n ↦ (a n).val,P.δ,P.pos_δ,fun n ↦ (f (a n)).2,hzero,hone⟩
  exact T.hasMildExample

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianCycle -/

/-! # A cyclic extension of a finite subgroup and its sections -/

section

namespace LightMixing.Layer

noncomputable section

abbrev Cycle (n : ℕ) := Multiplicative (ZMod n)

namespace Cycle

variable {n : ℕ} [NeZero n]

def val (i : Cycle n) := i.toAdd.val

theorem lt (i : Cycle n) : val i < n := ZMod.val_lt _

omit [NeZero n] in
theorem one : val (1 : Cycle n) = 0 := ZMod.val_zero

theorem card : Fintype.card (Cycle n) = n := by
  rw [Fintype.card_multiplicative,ZMod.card]

theorem val_inj : Function.Injective (@val n) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (ZMod.val_injective n h)

omit [NeZero n] in
theorem exists_val {m : ℕ} (hm : m < n) : ∃ i : Cycle n, val i = m :=
  ⟨Multiplicative.ofAdd (m : ZMod n),ZMod.val_natCast_of_lt hm⟩

theorem mul (i j : Cycle n) :
    val (i*j) = if val i + val j < n then val i + val j else val i + val j - n := by
  change (i.toAdd + j.toAdd).val = _
  rw [ZMod.val_add]
  change (val i + val j) % n = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have := lt i; have := lt j; omega)]

variable {G : Type} [CommGroup G] (K : Subgroup G) (x : G)

def extension : Subgroup G :=
  (Subgroup.zpowers (QuotientGroup.mk' K x)).comap (QuotientGroup.mk' K)

theorem member : x ∈ extension K x := Subgroup.mem_zpowers _

theorem mono : K ≤ extension K x := by
  intro y hy
  change QuotientGroup.mk' K y ∈ Subgroup.zpowers _
  rw [QuotientGroup.mk'_apply K y,(QuotientGroup.eq_one_iff _).mpr hy]
  exact Subgroup.one_mem _

theorem normal_form (ho : orderOf (QuotientGroup.mk' K x) = n)
    (y : G) (hy : y ∈ extension K x) :
    ∃ i : Cycle n, QuotientGroup.mk' K y = QuotientGroup.mk' K x ^ val i := by
  classical
  have hf : IsOfFinOrder (QuotientGroup.mk' K x) :=
    orderOf_pos_iff.mp (ho.symm ▸ NeZero.pos n)
  obtain ⟨m,hm,h⟩ := Finset.mem_image.mp (hf.mem_zpowers_iff_mem_range_orderOf.mp hy)
  rw [Finset.mem_range,ho] at hm
  obtain ⟨i,hi⟩ := exists_val hm
  exact ⟨i,by rw [hi]; exact h.symm⟩

def sectionAt (d : Cycle n → K) (i : Cycle n) : G := x ^ val i * (d i).val

omit [NeZero n] in
theorem project (d : Cycle n → K) (a : K) (i : Cycle n) :
    QuotientGroup.mk' K (a.val * sectionAt K x d i) =
      QuotientGroup.mk' K x ^ val i := by
  rw [sectionAt,map_mul,map_mul,map_pow,QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff _).mpr a.property, one_mul,
    QuotientGroup.mk'_apply K (d i).val,(QuotientGroup.eq_one_iff _).mpr (d i).property,mul_one]

omit [NeZero n] in
theorem section_mem (d : Cycle n → K) (i : Cycle n) :
    sectionAt K x d i ∈ extension K x :=
  Subgroup.mul_mem _ (Subgroup.pow_mem _ (member K x) _) (mono K x (d i).property)

variable (ho : orderOf (QuotientGroup.mk' K x) = n)

include ho in
theorem generates [DecidableEq G] (E : Finset G)
    (hE : Subgroup.closure (E : Set G) = K) :
    Subgroup.closure (↑(insert x E) : Set G) = extension K x := by
  let J := Subgroup.closure (↑(insert x E) : Set G)
  have hj : K ≤ J := by
    rw [← hE]
    exact Subgroup.closure_mono fun _ hg ↦ Finset.mem_insert_of_mem hg
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact member K y
    · exact mono K x (hE ▸ Subgroup.subset_closure h)
  intro y hy
  obtain ⟨i,hi⟩ := normal_form K x ho y hy
  have h : y / x ^ val i ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' K _ = _
    rw [map_div,map_pow,hi,div_self']
  have hx : x ∈ J := Subgroup.subset_closure (Finset.mem_insert_self _ _)
  simpa only [div_mul_cancel] using J.mul_mem (hj h) (J.pow_mem hx (val i))

def ι (d : Cycle n → K) (z : K × Cycle n) : extension K x :=
  ⟨z.1.val * sectionAt K x d z.2, Subgroup.mul_mem _ (mono K x z.1.property)
    (section_mem K x d z.2)⟩

include ho in
theorem bijective (d : Cycle n → K) : Function.Bijective (ι K x d) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    have he : a.val * sectionAt K x d i = b.val * sectionAt K x d j := congrArg Subtype.val h
    have ht := congrArg (QuotientGroup.mk' K) he
    rw [project,project] at ht
    have hij : i = j := val_inj (pow_injOn_Iio_orderOf
      (show val i < orderOf (QuotientGroup.mk' K x) by rw [ho]; exact lt _)
      (show val j < orderOf (QuotientGroup.mk' K x) by rw [ho]; exact lt _) ht)
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro y
    obtain ⟨i,hi⟩ := normal_form K x ho y y.property
    have h : y.val / sectionAt K x d i ∈ K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' K _ = _
      have hp := project K x d 1 i
      rw [OneMemClass.coe_one,one_mul] at hp
      rw [map_div,hi,hp,div_self']
    exact ⟨(⟨_,h⟩,i),Subtype.ext (div_mul_cancel _ _)⟩

def equiv (ho : orderOf (QuotientGroup.mk' K x) = n) (d : Cycle n → K) :
    K × Cycle n ≃ extension K x := Equiv.ofBijective _ (bijective K x ho d)

end Cycle
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianActive -/

/-! # Active residues and the two possible carries of a cyclic translation -/

section

open Finset

namespace LightMixing.Layer

noncomputable section

theorem half_part {I : Type} (s : Finset I) (P : I → Prop) :
    ∃ t : Finset I, t ⊆ s ∧ s.card ≤ 2*t.card ∧
      ((∀ i ∈ t, P i) ∨ (∀ i ∈ t, ¬ P i)) := by
  classical
  have h := card_filter_add_card_filter_not (s := s) P
  by_cases hc : s.card ≤ 2*(s.filter P).card
  · exact ⟨_,filter_subset P s,hc,.inl (fun i hi ↦ (mem_filter.mp hi).2)⟩
  exact ⟨_,filter_subset (fun i ↦ ¬ P i) s,by omega,.inr (fun i hi ↦ (mem_filter.mp hi).2)⟩

namespace Cycle

variable {n : ℕ} [NeZero n]

theorem retain (s : Finset (Cycle n)) (k : Cycle n) (L : ℕ) :
    ∃ t : Finset (Cycle n), t ⊆ s ∧ s.card ≤ t.card + L + 2 ∧
      ∀ i ∈ t, L < val (i*k) ∧ val (i*k) + 1 < n := by
  classical
  let P (i : Cycle n) := L < val (i*k) ∧ val (i*k) + 1 < n
  let t := s.filter P
  let r := s.filter (fun i ↦ ¬ P i)
  refine ⟨t,filter_subset P s,?_,fun i hi ↦ (mem_filter.mp hi).2⟩
  have hc : r.card ≤ (insert (n-1) (range (L+1))).card := by
    apply card_le_card_of_injOn (fun i ↦ val (i*k))
    · intro i hi
      have h := (mem_filter.mp hi).2
      simp only [P] at h
      have hl := lt (i*k)
      simp only [mem_coe,mem_insert,mem_range]
      omega
    · intro i _ j _ h
      exact mul_right_cancel (val_inj h)
  have hcard : t.card + r.card = s.card := card_filter_add_card_filter_not (s := s) P
  have hb := card_insert_le (n-1) (range (L+1))
  rw [card_range] at hb
  omega

/-- A large independent set, with at least n/8 origins yielding the same carry
for every fixed translation, avoiding the correction window at both ends. -/
theorem active (L : ℕ) (h : 6*(L+2) ≤ n) :
    ∃ (T : Finset (Cycle n)) (C : Cycle n → Finset (Cycle n)),
      (∀ i ∈ T, L < val i ∧ val i + 1 < n) ∧
      (∀ i ∈ T, ∀ j ∈ T, val j ≠ val i + 1) ∧
      (∀ k, C k ⊆ T ∧ Fintype.card (Cycle n) ≤ 8 * (C k).card) ∧
      (∀ k, (∀ i ∈ C k, L < val (i*k)) ∧
        ((∀ i ∈ C k, val i + val k < n) ∨ (∀ i ∈ C k, ¬ val i + val k < n))) := by
  classical
  obtain ⟨s,_,hs,hs'⟩ := retain (univ : Finset (Cycle n)) 1 L
  rw [card_univ,card] at hs
  simp only [mul_one] at hs'
  obtain ⟨T,hT,ht,hpar⟩ := half_part s fun i ↦ val i % 2 = 0
  have hp (k : Cycle n) :
      ∃ C : Finset (Cycle n), (C ⊆ T ∧ Fintype.card (Cycle n) ≤ 8*C.card) ∧
        (∀ i ∈ C, L < val (i*k)) ∧
        ((∀ i ∈ C, val i + val k < n) ∨ (∀ i ∈ C, ¬ val i + val k < n)) := by
    obtain ⟨r,hr,hc,hr'⟩ := retain T k L
    obtain ⟨C,hC,hcard,hp⟩ := half_part r fun i ↦ val i + val k < n
    exact ⟨C,⟨hC.trans hr, by rw [card]; omega⟩,fun i hi ↦ (hr' i (hC hi)).1,hp⟩
  choose C hc hc' using hp
  refine ⟨T,C,fun i hi ↦ hs' i (hT hi),?_,hc,hc'⟩
  intro i hi j hj
  rcases hpar with he|ho
  · have := he i hi
    have := he j hj
    omega
  · have := ho i hi
    have := ho j hj
    omega

end Cycle
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianWalk -/

/-! # Resolving an arbitrary cyclic carry into individual old generators -/

section

namespace LightMixing.Layer.Stage

noncomputable section

variable {G : Type} [CommGroup G] (A : Stage G)

/-- A walk from y to the identity by signed generators. -/
def walk (y : G) (N : ℕ) : Prop :=
  ∃ d : ℕ → A.K, (d 0).val = y ∧ (∀ i, N ≤ i → (d i).val = 1) ∧
    ∀ i, A.allowed ((d i).val / (d (i+1)).val)

theorem extend_walk {a y : G} (ha : A.allowed a) {N : ℕ} (hy : A.walk y N) :
    A.walk (a*y) (N+1) := by
  obtain ⟨d,hd,he,hf⟩ := hy
  let f : ℕ → A.K
    | 0 => ⟨a * (d 0).val, A.K.mul_mem (A.allowed_mem ha) (d 0).property⟩
    | n+1 => d n
  refine ⟨f,by simp [f,hd],?_,?_⟩
  · rintro (_|i) hi
    · omega
    exact he i (by omega)
  rintro (_|i)
  · simpa only [f,mul_div_cancel_right] using ha
  exact hf i

theorem walk_exists (y : G) (hy : y ∈ A.K) : ∃ L, A.walk y L := by
  rw [← A.generate] at hy
  induction hy using Subgroup.closure_induction_left with
  | one =>
    refine ⟨0,fun _ ↦ 1,rfl,fun _ _ ↦ rfl,fun i ↦ Or.inl (div_self' _)⟩
  | mul_left x hx y _ ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨_,A.extend_walk (a := x) (.inr (.inl hx)) hN⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨_,A.extend_walk (a := x⁻¹) (.inr (.inr (by rwa [inv_inv]))) hN⟩

theorem walk_uniform :
    ∃ L, ∀ y ∈ A.K, A.walk y L := by
  choose N hN using fun y : A.K ↦ A.walk_exists _ y.property
  refine ⟨Finset.univ.sup N,?_⟩
  intro y hy
  obtain ⟨d,hd,he,hf⟩ := hN ⟨y,hy⟩
  exact ⟨d,hd,fun i hi ↦ he i ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hi),hf⟩

end
end LightMixing.Layer.Stage
end

/-! ## LightMixing.GaussianCyclicCarry -/

/-! # Cyclic translations with a corrected section -/

section

namespace LightMixing.Layer.Cycle

noncomputable section

variable {G : Type} [CommGroup G] {n : ℕ} [NeZero n] {A : Stage G}
  (x : G) (d : ℕ → A.K)

def wrap (i k : Cycle n) := if val i + val k < n then (1 : G) else x^n

theorem power (i k : Cycle n) : x ^ val i * x ^ val k = wrap x i k * x ^ val (i*k) := by
  rw [← pow_add,wrap,mul]
  split
  · rw [one_mul]
  rw [← pow_add, Nat.add_sub_of_le (by omega)]

def R (i : Cycle n) := x ^ val i * (d (val i)).val

def shift (a : G) (k i : Cycle n) :=
  a * wrap x i k * (d (val i)).val / (d (val (i*k))).val

theorem shift_spec (a : G) (k i : Cycle n) :
    a * x ^ val k * R x d i = shift x d a k i * R x d (i*k) := by
  rw [shift,R,R,mul_comm (x ^ val (i*k)),← mul_assoc (_ / _),div_mul_cancel]
  calc
    _ = a * (x ^ val i * x ^ val k) * (d (val i)).val := by ac_rfl
    _ = _ := by rw [power]; ac_rfl

variable {L : ℕ} (h₀ : (d 0).val = x^n) (h₁ : ∀ m, L ≤ m → (d m).val = 1)

omit [NeZero n] in
include h₀ in
theorem shift_mem {a : G} (ha : a ∈ A.K) (k i : Cycle n) : shift x d a k i ∈ A.K := by
  have hw : wrap x i k ∈ A.K := by
    unfold wrap
    split
    · exact A.K.one_mem
    rw [← h₀]
    exact (d 0).property
  exact A.K.div_mem (A.K.mul_mem (A.K.mul_mem ha hw) (d _).property) (d _).property

include h₀ h₁ in
theorem translate (ho : orderOf (QuotientGroup.mk' A.K x) = n)
    (T : Finset (Cycle n)) (C : Cycle n → Finset (Cycle n))
    (ht : ∀ i ∈ T, L < val i ∧ val i + 1 < n)
    (hc : ∀ k, C k ⊆ T)
    (hp : ∀ k, (∀ i ∈ C k, L < val (i*k)) ∧
        ((∀ i ∈ C k, val i + val k < n) ∨ (∀ i ∈ C k, ¬ val i + val k < n)))
    (g : G) (hg : g ∈ extension A.K x) (hn : g ∉ A.K) :
    ∃ k : Cycle n, k ≠ 1 ∧ ∃ (u : Cycle n → G) (a : G),
      (∀ i, u i ∈ A.K ∧ g * R x d i = u i * R x d (i*k)) ∧
      (∀ i ∈ C k, u i = a) := by
  obtain ⟨k,hk⟩ := normal_form A.K x ho g hg
  have hne : k ≠ 1 := by
    intro he
    rw [he,one,pow_zero] at hk
    exact hn ((QuotientGroup.eq_one_iff _).mp hk)
  let b := g / x ^ val k
  have hb : b ∈ A.K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' A.K _ = _
    rw [show b = g / x ^ val k from rfl,map_div,map_pow,hk,div_self']
  have hu (i : Cycle n) : shift x d b k i ∈ A.K ∧
      g * R x d i = shift x d b k i * R x d (i*k) := by
    refine ⟨shift_mem x d h₀ hb k i,?_⟩
    rw [← shift_spec,show b * x ^ val k = g from div_mul_cancel _ _]
  have hs (i : Cycle n) (hi : i ∈ C k) : shift x d b k i = b * wrap x i k := by
    rw [shift,h₁ _ (ht _ (hc k hi)).1.le,h₁ _ ((hp k).1 _ hi).le,mul_one,div_one]
  refine ⟨k,hne,shift x d b k,?_⟩
  rcases (hp k).2 with h|h
  · exact ⟨b,hu,fun i hi ↦ by rw [hs _ hi,wrap,ite_eq_left (h i hi),mul_one]⟩
  exact ⟨b*x^n,hu,fun i hi ↦ by rw [hs _ hi,wrap,ite_eq_right (h i hi)]⟩

include h₀ h₁ in
theorem advance (hw : ∀ i, A.allowed ((d i).val / (d (i+1)).val))
    (hn : 6*(L+2) ≤ n) (T : Finset (Cycle n))
    (ht : ∀ i ∈ T, L < val i ∧ val i + 1 < n)
    (hi : ∀ i ∈ T, ∀ j ∈ T, val j ≠ val i + 1)
    (i : Cycle n) :
    ∃ j a, x * R x d i = a * R x d j ∧
      ((a = 1 ∧ (i ∉ T ∨ j ∉ T)) ∨ (A.allowed a ∧ i ∉ T ∧ j ∉ T)) := by
  obtain ⟨k,hk⟩ := exists_val (show 1 < n by omega)
  have h := shift_spec x d 1 k i
  rw [hk,pow_one,one_mul] at h
  refine ⟨i*k,_,h,?_⟩
  have hj := mul i k
  rw [hk] at hj
  by_cases hv : val i + 1 < n
  · rw [ite_eq_left hv] at hj
    rw [shift,wrap,hk,ite_eq_left hv,hj,one_mul,one_mul]
    by_cases hm : L ≤ val i
    · left
      rw [h₁ _ hm,h₁ _ (by omega),div_one]
      exact ⟨rfl,or_iff_not_imp_left.mpr fun hh hj' ↦ hi i (not_not.mp hh) _ hj' hj⟩
    right
    refine ⟨hw _,fun hm' ↦ hm (ht _ hm').1.le,?_⟩
    intro hj'
    have := (ht _ hj').1
    omega
  have := lt i
  rw [ite_eq_right hv,Nat.sub_eq_zero_of_le (by omega)] at hj
  left
  rw [shift,wrap,hk,ite_eq_right hv,hj,h₀,h₁ _ (by omega),one_mul,mul_one,div_self']
  exact ⟨rfl,.inl (fun h ↦ hv (ht _ h).2)⟩

end
end LightMixing.Layer.Cycle
end

/-! ## LightMixing.GaussianInitial -/

/-! # Choosing the initial two positive events -/

section

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

def blank (G : Type) [CommGroup G] : Stage G where
  K := ⊥
  finite := inferInstance
  E := ∅
  generate := by simp
  color := fun _ ↦ 0
  avoid := by simp

def Block.blank {A : Stage G} (B : Block A) : Stage G where
  K := B.K
  finite := Fintype.ofEquiv _ B.equiv
  E := B.E
  generate := B.gen
  color := fun _ ↦ 0
  avoid := by simp

theorem seed [Countable G]
    (h : ∀ A : Stage G, ∀ N : ℕ, ∃ B : Block A, N ≤ Fintype.card B.I) :
    HasMildExample G := by
  classical
  obtain ⟨B,hB⟩ := h (blank G) 3
  let A := B.blank
  have hA : 3 ≤ Fintype.card A.K := by
    exact hB.trans (Fintype.card_le_of_injective
      (fun i ↦ (show A.K from B.equiv (1,i)))
      (fun i j he ↦ (Prod.mk.inj (B.equiv.injective he)).2))
  obtain ⟨D,_⟩ := h A 1
  obtain ⟨x,hx,hn⟩ := D.new
  let J := Finset.univ.image (fun i : A.K ↦ i.val)
  have hex : ¬ J ⊆ {1,(x*x)⁻¹} := by
    intro hf
    have hcard := Finset.card_le_card hf
    have hu : J.card = Fintype.card A.K := by
      unfold J
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_univ]
    have ht := Finset.card_insert_le (1 : G) {(x*x)⁻¹}
    rw [Finset.card_singleton] at ht
    omega
  obtain ⟨u,hu,hm⟩ := Finset.not_subset.mp hex
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
  let E := insert x A.E
  let K : Subgroup G := Subgroup.closure (E : Set G)
  have hsub : K ≤ D.K := by
    unfold K
    rw [← D.gen]
    apply Subgroup.closure_mono
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|ha
    · exact hx
    exact D.inc ha
  let _ : Fintype D.K := D.blank.finite
  have : Finite K := Finite.of_injective (Subgroup.inclusion hsub)
    (Subgroup.inclusion_injective hsub)
  have hAK : A.K ≤ K := by
    rw [← A.generate]
    exact Subgroup.closure_mono (by intro g hg; exact Finset.mem_insert_of_mem hg)
  let t := i.val * x
  have ht : t ∈ K := K.mul_mem (hAK i.property)
    (Subgroup.subset_closure (Finset.mem_insert_self x A.E))
  have hnot : t ∉ A.K := fun h ↦ hn (by
    simpa only [t,mul_div_cancel_left] using A.K.div_mem h i.property)
  have ht1 : t ≠ 1 := fun he ↦ hnot (he.symm ▸ A.K.one_mem)
  have hE : ∀ g ∈ E, g ≠ t ∧ g ≠ t⁻¹ := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|ha
    · constructor
      · exact fun h ↦ hm.1 (mul_right_cancel
          (show i.val * g = 1 * g by rw [one_mul]; exact h.symm))
      · intro hh
        have h : i.val * (g*g) = 1 := by
          rw [← mul_assoc]
          exact mul_eq_one_iff_eq_inv.mpr (by rw [← show t = i.val * g from rfl,hh,inv_inv])
        exact hm.2 (mul_eq_one_iff_eq_inv.mp h)
    · have hg := A.gen_mem ha
      exact ⟨fun he ↦ hnot (he ▸ hg),fun he ↦ hnot ((A.K.inv_mem_iff).mp (he ▸ hg))⟩
  let c (g : G) : ℝ := if g = 1 then 0 else if g = t then 1 else 2
  have c0 (g : G) : c g = 0 ↔ g = 1 := by
    by_cases hg : g = 1
    · simp [c,hg]
    by_cases ht : g = t <;> simp [c,hg,ht]
  have c1 (g : G) : c g = 1 ↔ g = t := by
    by_cases hg : g = 1
    · simp [c,hg,ht1.symm]
    by_cases ht : g = t <;> simp [c,hg,ht,ht1]
  let S : Stage G := ⟨K,Fintype.ofFinite K,E,rfl,c,by
    intro g hg y _ hy hy'
    rw [c0] at hy
    rw [c1,hy,one_mul] at hy'
    exact (hE g hg).1 hy'⟩
  refine of_blocks S ?_ ⟨1,K.one_mem,(c0 _).mpr rfl⟩ ⟨t,ht,(c1 _).mpr rfl⟩ h
  intro g hg y _ hy hy'
  have he := (c0 _).mp hy'
  rw [(c1 _).mp hy, mul_comm] at he
  exact (hE g hg).2 (mul_eq_one_iff_eq_inv.mp he)

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianOrders -/

/-! # A dichotomy for infinite abelian torsion groups -/

section

open Set

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

def kernel (G : Type) [CommGroup G] (m : ℕ) := {x : G | x ^ m = 1}

theorem finite_kernel_mul {m n : ℕ} (hm : (kernel G m).Finite) (hn : (kernel G n).Finite) :
    (kernel G (m * n)).Finite := by
  apply Set.Finite.of_finite_fibers (fun x : G ↦ x ^ m)
  · apply hn.subset
    rintro _ ⟨x,hx,rfl⟩
    exact show (x ^ m) ^ n = 1 by rw [← pow_mul]; exact hx
  rintro _ ⟨x,_,rfl⟩
  refine (hm.image (fun y ↦ y*x)).subset ?_
  rintro y ⟨_,hy⟩
  change y ^ m = x ^ m at hy
  exact ⟨y/x,show (y/x)^m = 1 by rw [div_pow,hy,div_self'],div_mul_cancel _ _⟩

theorem finite_kernel (hf : ∀ p : ℕ, p.Prime → (kernel G p).Finite)
    (n : ℕ) (hn : 0 < n) : (kernel G n).Finite := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      simp [kernel]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    exact finite_kernel_mul (hf _ hp) (ih m (by nlinarith [hp.one_lt]) hm)

theorem orders [Infinite G] (ht : ∀ x : G, orderOf x ≠ 0) :
    (∀ n : ℕ, ∃ x : G, n < orderOf x) ∨ ∃ p : ℕ, p.Prime ∧ (kernel G p).Infinite := by
  by_cases hp : ∃ p : ℕ, p.Prime ∧ (kernel G p).Infinite
  · exact .inr hp
  left
  push Not at hp
  intro n
  by_contra! h
  apply (Set.infinite_univ : (Set.univ : Set G).Infinite)
  refine (finite_kernel hp n.factorial (Nat.factorial_pos _)).subset ?_
  intro x _
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (Nat.pos_of_ne_zero (ht x)) (h x))

theorem large_modulo (h : ∀ n : ℕ, ∃ x : G, n < orderOf x)
    (K : Subgroup G) [Fintype K] (n : ℕ) :
    ∃ x : G, n < orderOf (QuotientGroup.mk' K x) := by
  obtain ⟨x,hx⟩ := h (n * Fintype.card K)
  let m := orderOf (QuotientGroup.mk' K x)
  have hq : orderOf (QuotientGroup.mk' K x) ∣ orderOf x := by
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow,pow_orderOf_eq_one,map_one]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hq (lt_of_le_of_lt (Nat.zero_le _) hx)
  have hmem : x ^ m ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' K _ = _
    rw [map_pow]
    exact pow_orderOf_eq_one _
  let y : K := ⟨x ^ m,hmem⟩
  have hy : x ^ (m * orderOf y) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val (pow_orderOf_eq_one y)
  refine ⟨x,lt_of_not_ge fun hmn ↦ hx.not_ge ?_⟩
  exact (orderOf_le_of_pow_eq_one (Nat.mul_pos hm (orderOf_pos y)) hy).trans
    (Nat.mul_le_mul hmn orderOf_le_card_univ)

theorem prime_modulo {p : ℕ} (hp : p.Prime) (hi : (kernel G p).Infinite)
    (K : Subgroup G) [Fintype K] :
    ∃ x : G, x ^ p = 1 ∧ orderOf (QuotientGroup.mk' K x) = p ∧ x ∉ K := by
  have h : ¬ kernel G p ⊆ (K : Set G) :=
    fun hs ↦ hi ((Set.finite_coe_iff.mp (inferInstance : Finite K)).subset hs)
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
  have : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨x,hx,orderOf_eq_prime ?_ ?_,hn⟩
  · rw [← map_pow,show x^p = 1 from hx,map_one]
  exact mt (QuotientGroup.eq_one_iff _).mp hn

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianCyclicBlock -/

/-! # The unbounded-order case of the appendix -/

section

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G]

theorem cyclic_blocks (h : ∀ n : ℕ, ∃ x : G, n < orderOf x)
    (A : Stage G) (N : ℕ) :
    ∃ B : Block A, N ≤ Fintype.card B.I := by
  classical
  obtain ⟨L,hL⟩ := A.walk_uniform
  obtain ⟨x,hx⟩ := large_modulo h A.K (N + 6*(L+2))
  let n := orderOf (QuotientGroup.mk' A.K x)
  have hn : N + 6*(L+2) < n := hx
  have hne : NeZero n := ⟨by omega⟩
  have hh : 6*(L+2) ≤ n := by omega
  have hnm : x ∉ A.K := by
    intro hmem
    rw [QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr hmem,orderOf_one] at hx
    omega
  have hy : x ^ n ∈ A.K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' A.K _ = _
    rw [map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨d,h₀,h₁,hw⟩ := hL (x ^ n) hy
  obtain ⟨T,C,ht,hi,hc,hp⟩ := Cycle.active L hh
  let B : Block A := {
    I := Cycle n
    fi := inferInstance
    gi := inferInstance
    K := Cycle.extension A.K x
    F := {x}
    E := insert x A.E
    gen := Cycle.generates A.K x (n := n) rfl A.E A.generate
    mono := Cycle.mono _ _
    inc := fun _ he ↦ Finset.mem_insert_of_mem he
    old_or_new := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | h
      · exact Or.inr (Finset.mem_singleton_self _)
      exact Or.inl h
    new := ⟨x,Finset.mem_insert_self _ _,hnm⟩
    s := Cycle.R x d
    equiv := Cycle.equiv A.K x rfl fun i ↦ d (Cycle.val i)
    spec := fun _ _ ↦ rfl
    T := T
    C := C
    size := fun k _ ↦ hc k
    carry := Cycle.translate x d h₀ h₁ rfl T C ht (fun k ↦ (hc k).1) hp
    move := by
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact Cycle.advance x d h₀ h₁ hw hh T ht hi }
  refine ⟨B,?_⟩
  change N ≤ Fintype.card (Cycle n)
  rw [Cycle.card]
  omega

theorem unbounded_example [Countable G] (h : ∀ n : ℕ, ∃ x : G, n < orderOf x) :
    HasMildExample G := seed (cyclic_blocks h)

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianPack -/

/-! # Products of independent prime-order extensions -/

section

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G] {p : ℕ}

structure Pack (A : Stage G) (k : Cycle p) where
  I : Type
  fi : Fintype I
  gi : CommGroup I
  K : Subgroup G
  E : Finset G
  gen : Subgroup.closure (E : Set G) = K
  mono : A.K ≤ K
  inc : A.E ⊆ E
  s : I → G
  mul : ∀ i j, s (i*j) = s i * s j
  equiv : A.K × I ≃ K
  spec : ∀ x i, (equiv (x,i)).val = x.val * s i
  χ : I → Cycle p
  move : ∀ g ∈ E, g ∉ A.E → ∀ i, ∃ j, g * s i = s j ∧ χ j = χ i * k

attribute [instance] Pack.fi Pack.gi

namespace Pack

variable {A : Stage G} {k : Cycle p}

def start (A : Stage G) (k : Cycle p) : Pack A k where
  I := Cycle 1
  fi := inferInstance
  gi := inferInstance
  K := A.K
  E := A.E
  gen := A.generate
  mono := le_rfl
  inc := Finset.Subset.refl _
  s := fun _ ↦ 1
  mul := by simp
  equiv := Equiv.prodUnique _ _
  spec := by simp
  χ := fun _ ↦ 1
  move := fun _ he hn ↦ False.elim (hn he)

variable [NeZero p]

theorem power_mul (x : G) (hx : x^p = 1) (i j : Cycle p) :
    x ^ (i*j).val = x ^ i.val * x ^ j.val := by
  rw [Cycle.mul,← pow_add]
  split
  · rfl
  next h =>
    have hh := congrArg (fun a : ℕ ↦ x ^ a) (Nat.sub_add_cancel (le_of_not_gt h))
    simp only [pow_add,hx,mul_one] at hh
    rw [pow_add]
    exact hh

theorem augment (hp : p.Prime) (hi : (kernel G p).Infinite) (hk : k.val = 1)
    (B : Pack A k) :
    ∃ D : Pack A k, Fintype.card B.I * p = Fintype.card D.I ∧
      ∃ g ∈ D.E, g ∉ A.K := by
  classical
  let _ : Fintype B.K := Fintype.ofEquiv _ B.equiv
  obtain ⟨x,hx,ho,hn⟩ := prime_modulo hp hi B.K
  let H : A.K × (B.I × Cycle p) ≃ Cycle.extension B.K x :=
    (Equiv.prodAssoc _ _ _).symm |>.trans
      ((B.equiv.prodCongr (Equiv.refl _)).trans (Cycle.equiv B.K x ho (fun _ ↦ 1)))
  let D : Pack A k := {
    I := B.I × Cycle p
    fi := inferInstance
    gi := inferInstance
    K := Cycle.extension B.K x
    E := insert x B.E
    gen := Cycle.generates B.K x ho B.E B.gen
    mono := B.mono.trans (Cycle.mono _ _)
    inc := fun _ he ↦ Finset.mem_insert_of_mem (B.inc he)
    s := fun z ↦ B.s z.1 * x ^ z.2.val
    mul := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      simp only [Prod.mk_mul_mk,B.mul,power_mul x hx]
      ac_rfl
    equiv := H
    spec := by
      rintro y ⟨i,a⟩
      change (B.equiv (y,i)).val * (x ^ a.val * (1 : B.K).val) = _
      rw [B.spec,OneMemClass.coe_one,mul_one,mul_assoc]
    χ := fun z ↦ B.χ z.1 * z.2
    move := by
      rintro g hg hn ⟨i,a⟩
      rcases Finset.mem_insert.mp hg with h|h
      · refine ⟨(i,a*k),?_,?_⟩
        · rw [h,power_mul x hx,hk,pow_one]
          ac_rfl
        · exact (mul_assoc _ _ _).symm
      obtain ⟨j,hj,hj'⟩ := B.move g h hn i
      refine ⟨(j,a),?_,?_⟩
      · rw [← mul_assoc,hj]
      · rw [hj',mul_right_comm] }
  refine ⟨D,?_,x,Finset.mem_insert_self _ _,fun h ↦ hn (B.mono h)⟩
  change _ = Fintype.card (B.I × Cycle p)
  rw [Fintype.card_prod,Cycle.card]

theorem many (hp : p.Prime) (hi : (kernel G p).Infinite) (hk : k.val = 1)
    (A : Stage G) (N : ℕ) : ∃ D : Pack A k, N ≤ Fintype.card D.I ∧
      ∃ g ∈ D.E, g ∉ A.K := by
  induction N with
  | zero =>
    obtain ⟨D,_,hD⟩ := augment hp hi hk (start A k)
    exact ⟨D,Nat.zero_le _,hD⟩
  | succ n ih =>
    obtain ⟨B,hB,_⟩ := ih
    obtain ⟨D,h,hD⟩ := augment hp hi hk B
    have hb := Fintype.card_pos (α := B.I)
    exact ⟨D,by nlinarith [hp.one_lt],hD⟩

end Pack
end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianPrimeBlock -/

/-! # The bounded-order case of the appendix -/

section

namespace LightMixing.Layer

noncomputable section

variable {G : Type} [CommGroup G] {p : ℕ}

namespace Pack

variable {A : Stage G} {k : Cycle p} (B : Pack A k)

theorem s_one : B.s 1 = 1 :=
  mul_left_cancel (show B.s 1 * B.s 1 = B.s 1 * 1 by rw [← B.mul,one_mul,mul_one])

theorem active [NeZero p] (hk : k.val = 1) :
    ∃ T : Finset B.I, Fintype.card B.I ≤ 8*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, B.χ j ≠ B.χ i * k := by
  obtain ⟨s,_,hs,he⟩ := half_part Finset.univ (fun i ↦ (B.χ i).val + 1 < p)
  obtain ⟨T,ht,ht',hpar⟩ := half_part s fun i ↦ (B.χ i).val % 2 = 0
  rw [Finset.card_univ] at hs
  refine ⟨T,by omega,?_⟩
  intro i hi j hj h
  have hval := congrArg Cycle.val h
  rw [Cycle.mul,hk] at hval
  rcases he with he|he
  · rw [ite_eq_left (he _ (ht hi))] at hval
    rcases hpar with hp|hp
    · have := hp _ hi
      have := hp _ hj
      omega
    · have := hp _ hi
      have := hp _ hj
      omega
  rw [ite_eq_right (he _ (ht hi))] at hval
  have := he _ (ht hj)
  have := Cycle.lt (B.χ i)
  have hh := Cycle.lt k
  omega

theorem carry (g : G) (hg : g ∈ B.K) (hn : g ∉ A.K) :
    ∃ j : B.I, j ≠ 1 ∧ ∃ a ∈ A.K, ∀ i, g * B.s i = a * B.s (i*j) := by
  obtain ⟨⟨a,j⟩,h⟩ := B.equiv.surjective ⟨g,hg⟩
  have he : a.val * B.s j = g := (B.spec _ _).symm.trans (congrArg Subtype.val h)
  have hj : j ≠ 1 := by
    intro h
    rw [h,B.s_one,mul_one] at he
    exact hn (he ▸ a.property)
  exact ⟨j,hj,a.val,a.property,fun i ↦ by rw [← he,B.mul]; ac_rfl⟩

end Pack

theorem prime_blocks (hp : p.Prime) (hi : (kernel G p).Infinite)
    (A : Stage G) (N : ℕ) : ∃ B : Block A, N ≤ Fintype.card B.I := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k,hk⟩ := Cycle.exists_val hp.one_lt
  obtain ⟨B,hB,hnew⟩ := Pack.many hp hi hk A N
  obtain ⟨T,hT,ht⟩ := B.active hk
  let D : Block A := {
    I := B.I
    fi := inferInstance
    gi := inferInstance
    K := B.K
    F := B.E \ A.E
    E := B.E
    gen := B.gen
    mono := B.mono
    inc := B.inc
    old_or_new := by
      intro g hg
      exact or_iff_not_imp_left.mpr fun h ↦ Finset.mem_sdiff.mpr ⟨hg,h⟩
    new := hnew
    s := B.s
    equiv := B.equiv
    spec := B.spec
    T := T
    C := fun _ ↦ T
    size := fun _ _ ↦ ⟨Finset.Subset.refl _,hT⟩
    carry := by
      intro g hg hn
      obtain ⟨j,hj,a,ha,he⟩ := B.carry g hg hn
      exact ⟨j,hj,fun _ ↦ a,a,fun i ↦ ⟨ha,he i⟩,fun _ _ ↦ rfl⟩
    move := by
      intro g hg i
      obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
      obtain ⟨j,hj,hj'⟩ := B.move g hg hn i
      refine ⟨j,1,by rw [one_mul,hj],.inl ⟨rfl,?_⟩⟩
      exact or_iff_not_imp_left.mpr fun h hj ↦ ht _ (not_not.mp h) _ hj hj' }
  exact ⟨D,hB⟩

theorem prime_example [Countable G] (hp : p.Prime) (hi : (kernel G p).Infinite) :
    HasMildExample G := seed (prime_blocks hp hi)

end
end LightMixing.Layer
end

/-! ## LightMixing.GaussianGeneral -/

/-! # Proposition A.1 and the general countable-group conclusion of Theorem B

In the torsion case we use regular finite stages directly. When the orders
are unbounded, long cyclic extensions admit sections whose carries are
resolved into individual old generators. Otherwise the kernel of x ↦ xᵖ is
infinite for some prime p and supplies independent directions.
This approach does not require the subgroup classification in the text.
-/

section

open MeasureTheory Set Mixing
open scoped Mixing

namespace LightMixing

variable (G : Type) [CommGroup G] [Countable G] [Infinite G]

theorem mild_not_light : HasMildExample G := by
  by_cases h : ∃ x : G, orderOf x = 0
  · obtain ⟨x,hx⟩ := h
    exact example_of_infinite_order x hx
  push Not at h
  rcases Layer.orders h with hu | ⟨p,hp,hk⟩
  · exact Layer.unbounded_example hu
  exact Layer.prime_example hp hk

/-- Proposition A.1, with the forward-image convention of the paper. -/
theorem propositionA_1 :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (S : Mixing.System G X), IsMildlyMixing S.koopmanZeroRep ∧
        ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧
          0 < S.measure A ∧ 0 < S.measure B ∧
          Set.Infinite {g : G | S.measure (S.act g '' A ∩ B) = 0} := by
  obtain ⟨X,m,hX,S,hm,A,B,ha,hb,hp,hq,hi⟩ := (mild_not_light G).disjoint_times
  refine ⟨X,m,hX,S,hm,B,A,hb,ha,hq,hp,?_⟩
  refine (hi.image (f := fun g ↦ g⁻¹) inv_injective.injOn).mono ?_
  rintro _ ⟨g,hg,rfl⟩
  have hinv (g : G) (x : X) : S.act g (S.act g⁻¹ x) = x := by
    change (S.act g ∘ S.act g⁻¹) x = x
    rw [← S.act_mul,mul_inv_cancel,S.act_one,id_eq]
  have he : S.act g⁻¹ '' B = S.act g ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact show S.act g (S.act g⁻¹ x) ∈ B by rwa [hinv]
    · intro hy
      exact ⟨S.act g y,hy,by simpa only [inv_inv] using hinv g⁻¹ y⟩
  change S.measure (S.act g⁻¹ '' B ∩ A) = 0
  rw [he,inter_comm]
  exact hg

/-- Theorem B, negative conclusion for every countably infinite abelian group. -/
theorem theoremB_no_family_general (F : Set (Ultrafilter G)) :
    ¬ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (T : Mixing.System G Y),
      T.IsLightlyMixing ↔ T.IsUMixing F := (mild_not_light G).no_family F

/-- One pair of standard actions separates the two properties for every family. -/
theorem theoremB_same_mixing_general :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (S : Mixing.System G X) (Y : Mixing.System G (G × ℕ → ℝ)),
      Y.IsLightlyMixing ∧ ¬ S.IsLightlyMixing ∧
      ∀ F : Set (Ultrafilter G), Y.IsUMixing F ↔ S.IsUMixing F := by
  obtain ⟨X,m,hX,S,hm,hl⟩ := mild_not_light G
  obtain ⟨Y,hF,hL⟩ := theorem3_3_standard S
  exact ⟨X,m,hX,S,Y,hL.mpr hm,hl,hF⟩

end LightMixing
end
