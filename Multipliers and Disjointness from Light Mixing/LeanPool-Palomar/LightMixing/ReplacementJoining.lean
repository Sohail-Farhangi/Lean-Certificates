module

public import LightMixing.Packing
public import LightMixing.SupportFactors
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! ## LightMixing.DegreePriority -/

/-! # Random priorities and signs on finite label sets -/

section

noncomputable section

open Finset Equiv
open scoped BigOperators Classical symmDiff

namespace LightMixing

variable {L : Type*} [LinearOrder L]

/-- The site whose priority is least in the nonempty window. -/
def priorityWinner (p : Perm L) (A : Finset L) (hA : A.Nonempty) : L :=
  p.symm ((A.image p).min' (hA.image p))

theorem priorityWinner_mem (p : Perm L) (A : Finset L) (hA : A.Nonempty) :
    priorityWinner p A hA ∈ A := by
  obtain ⟨a,ha,e⟩ := mem_image.mp ((A.image p).min'_mem (hA.image p))
  rwa [priorityWinner, ← e, p.symm_apply_apply]

theorem priorityWinner_le (p : Perm L) (A : Finset L) (hA : A.Nonempty)
    {a : L} (ha : a ∈ A) : p (priorityWinner p A hA) ≤ p a := by
  rw [priorityWinner, p.apply_symm_apply]
  exact min'_le _ _ (mem_image_of_mem p ha)

theorem priorityWinner_eq_iff (p : Perm L) (A : Finset L) (hA : A.Nonempty)
    {a : L} (ha : a ∈ A) : priorityWinner p A hA = a ↔ ∀ j ∈ A, p a ≤ p j := by
  constructor
  · rintro rfl j hj
    exact priorityWinner_le p A hA hj
  · intro h
    exact p.injective (le_antisymm (priorityWinner_le p A hA ha)
      (h _ (priorityWinner_mem _ _ _)))

variable [Fintype L]

private theorem winner_exchange (A : Finset L) (hA : A.Nonempty)
    {i j : L} (hi : i ∈ A) (hj : j ∈ A) :
    (𝔼 p : Perm L, if priorityWinner p A hA = i then (1 : ℝ) else 0) =
    𝔼 p : Perm L, if priorityWinner p A hA = j then (1 : ℝ) else 0 := by
  apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j))
  intro p
  have hs (x : L) (hx : x ∈ A) : Equiv.swap i j x ∈ A := by
    rw [Equiv.swap_apply_def]
    split
    · exact hj
    split
    · exact hi
    · exact hx
  have h : priorityWinner p A hA = i ↔ priorityWinner (p * Equiv.swap i j) A hA = j := by
    rw [priorityWinner_eq_iff _ _ _ hi, priorityWinner_eq_iff _ _ _ hj]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    constructor
    · exact fun f x hx ↦ f _ (hs _ hx)
    · intro f x hx
      simpa using f _ (hs _ hx)
  exact if_congr h rfl rfl

/-- A uniformly random priority order chooses each site with probability 1/card. -/
theorem priorityWinner_uniform (A : Finset L) (hA : A.Nonempty) {i : L} (hi : i ∈ A) :
    (𝔼 p : Perm L, if priorityWinner p A hA = i then (1 : ℝ) else 0) = 1 / (A.card : ℝ) := by
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  rw [eq_div_iff hcard.ne', mul_comm]
  calc
    _ = ∑ _j ∈ A, 𝔼 p : Perm L, if priorityWinner p A hA = i then (1 : ℝ) else 0 := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ A, 𝔼 p : Perm L, if priorityWinner p A hA = j then (1 : ℝ) else 0 :=
      sum_congr rfl (fun j hj ↦ winner_exchange A hA hi hj)
    _ = 1 := by
      rw [← expect_sum_comm]
      simp [priorityWinner_mem]

omit [Fintype L] in
theorem priorityWinner_union (p : Perm L) (A B : Finset L)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : priorityWinner p A hA ≠ priorityWinner p B hB) :
    priorityWinner p (A ∪ B) (hA.mono subset_union_left) ∈ A ∆ B := by
  let j := priorityWinner p (A ∪ B) (hA.mono subset_union_left)
  have hj := mem_union.mp (priorityWinner_mem p (A ∪ B) (hA.mono subset_union_left))
  have hn : ¬(j ∈ A ∧ j ∈ B) := by
    rintro ⟨ha,hb⟩
    apply h
    have h₁ : priorityWinner p A hA = j := (priorityWinner_eq_iff _ _ _ ha).mpr
      (fun k hk ↦ priorityWinner_le p _ _ (mem_union_left _ hk))
    have h₂ : priorityWinner p B hB = j := (priorityWinner_eq_iff _ _ _ hb).mpr
      (fun k hk ↦ priorityWinner_le p _ _ (mem_union_right _ hk))
    exact h₁.trans h₂.symm
  rw [mem_symmDiff]
  change j ∈ A ∧ j ∉ B ∨ j ∈ B ∧ j ∉ A
  change j ∈ A ∨ j ∈ B at hj
  tauto

/-- The expected mismatch of the two chosen labels is the normalized
symmetric difference, with the union as denominator. -/
theorem priorityWinner_mismatch (A B : Finset L) (hA : A.Nonempty) (hB : B.Nonempty) :
    (𝔼 p : Perm L, if priorityWinner p A hA = priorityWinner p B hB then (0 : ℝ) else 1) =
      ((A ∆ B).card : ℝ) / (A ∪ B).card := by
  let U := A ∪ B
  have hU : U.Nonempty := hA.mono subset_union_left
  have he (p : Perm L) : (if priorityWinner p A hA = priorityWinner p B hB then (0 : ℝ) else 1) =
      ∑ j ∈ A ∆ B, if priorityWinner p U hU = j then (1 : ℝ) else 0 := by
    rw [sum_ite_eq]
    by_cases h : priorityWinner p A hA = priorityWinner p B hB
    · have hw : priorityWinner p U hU = priorityWinner p A hA := by
        apply (priorityWinner_eq_iff _ _ _ (mem_union_left B (priorityWinner_mem _ _ _))).mpr
        intro k hk
        rcases mem_union.mp hk with ha|hb
        · exact priorityWinner_le _ _ _ ha
        · rw [h]
          exact priorityWinner_le _ _ _ hb
      have h₁ := priorityWinner_mem p A hA
      have h₂ := priorityWinner_mem p B hB
      rw [← h] at h₂
      rw [ite_eq_left h, hw]
      simp [mem_symmDiff, h₁, h₂]
    · rw [ite_eq_right h, ite_eq_left (priorityWinner_union p A B hA hB h)]
  simp_rw [he]
  rw [expect_sum_comm]
  have hsub (j : L) (hj : j ∈ A ∆ B) : j ∈ U := by
    rw [mem_symmDiff] at hj
    exact mem_union.mpr (hj.imp And.left And.left)
  calc
    _ = ∑ _j ∈ A ∆ B, (1 : ℝ) / U.card :=
      sum_congr rfl fun j hj ↦ priorityWinner_uniform U hU (hsub j hj)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end LightMixing
end
end

/-! ## LightMixing.DegreeSign -/

/-! # Second moment estimate for the random signs in the two-sheet construction -/

section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Classical

namespace LightMixing

variable {X L J : Type*} [MeasurableSpace X] {μ : Measure X}

theorem int_finite_average [Fintype J] (f : J → X → ℝ)
    (hf : ∀ j, Integrable (f j) μ) :
    (∫ x, 𝔼 j, f j x ∂μ) = 𝔼 j, ∫ x, f j x ∂μ := by
  simp only [Finset.expect_eq_sum_div_card,integral_div]
  rw [integral_finsetSum _ (fun j _ ↦ hf j)]

theorem integrable_finite_average [Fintype J] (f : J → X → ℝ)
    (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun x ↦ 𝔼 j, f j x) μ := by
  simp only [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun j _ ↦ hf j)).div_const _

variable [IsProbabilityMeasure μ]

theorem bounded_sign_integrable {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)

/-- Independent fair signs represented by all binary assignments. -/
def labelSign (s : L → Bool) (i : L) : ℝ := if s i then 1 else -1

@[simp] theorem labelSign_abs (s : L → Bool) (i : L) : |labelSign s i| = 1 := by
  unfold labelSign
  split <;> norm_num

@[simp] theorem labelSign_sq (s : L → Bool) (i : L) :
    labelSign s i * labelSign s i = 1 := by
  unfold labelSign
  split <;> norm_num

private def reverseSign (i : L) : Equiv.Perm (L → Bool) :=
  let f : (L → Bool) → (L → Bool) := fun s j ↦ if j = i then !(s j) else s j
  have hi : Function.Involutive f := by
    intro s
    funext j
    by_cases e : j = i <;> simp [f,e]
  ⟨f,f,hi,hi⟩

private theorem reverseSign_here (i : L) (s : L → Bool) :
    labelSign (reverseSign i s) i = -labelSign s i := by
  cases h : s i <;> norm_num [labelSign,reverseSign,h]

private theorem reverseSign_away {i j : L} (h : j ≠ i) (s : L → Bool) :
    labelSign (reverseSign i s) j = labelSign s j := by
  simp [labelSign,reverseSign,h]

/-- The centered sign product is exactly zero on equal labels. -/
def signError (s : L → Bool) (i j : L) : ℝ :=
  labelSign s i * labelSign s j - if i = j then 1 else 0

theorem signError_abs (s : L → Bool) (i j : L) : |signError s i j| ≤ 1 := by
  by_cases he : i = j
  · simp [signError,he]
  · simp [signError,he,abs_mul]

variable [Fintype L]

/-- Flipping a single unused label kills the covariance. -/
theorem signError_cov_zero {i j k l : L} (hi : k ≠ i) (hj : k ≠ j) (a b : ℝ) :
    (𝔼 s : L → Bool, a * signError s i j * (b * signError s k l)) = 0 := by
  by_cases hkl : k = l
  · simp [signError,hkl]
  let f := fun s : L → Bool ↦ a * signError s i j * (b * signError s k l)
  have h : (𝔼 s, f s) = 𝔼 s, -f s := by
    apply Fintype.expect_equiv (reverseSign k)
    intro s
    simp only [f,signError,reverseSign_here,reverseSign_away hi.symm,
      reverseSign_away hj.symm, reverseSign_away (Ne.symm hkl),ite_eq_right hkl]
    ring
  rw [Finset.expect_neg_distrib] at h
  change (𝔼 s, f s) = 0
  linarith

variable [MeasurableSpace L] [MeasurableSingletonClass L]

theorem signError_integrable {u v : X → L} (hu : Measurable u) (hv : Measurable v)
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (s : L → Bool) :
    Integrable (fun x ↦ f x * signError s (u x) (v x)) μ := by
  apply bounded_sign_integrable
  · exact hf.mul ((measurable_of_countable
      (fun w : L × L ↦ signError s w.1 w.2)).comp (hu.prodMk hv))
  · intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans (signError_abs _ _ _)

end LightMixing
end
end

/-! ## LightMixing.DegreeWindows -/

/-! # One deterministic priority assignment for finitely many windows -/

section

noncomputable section

open MeasureTheory Filter Set Equiv
open scoped BigOperators Classical symmDiff

namespace LightMixing

variable {X L J : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable family of nonempty finite sets. -/
structure LabelWindow (X L : Type*) [MeasurableSpace X] where
  labels : X → Finset L
  nonempty : ∀ x, (labels x).Nonempty
  measurable : ∀ i, MeasurableSet {x | i ∈ labels x}

namespace LabelWindow

variable [LinearOrder L] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

def pick (A : LabelWindow X L) (p : Perm L) (x : X) : L :=
  priorityWinner p (A.labels x) (A.nonempty x)

omit [MeasurableSingletonClass L] in
theorem measurable_pick (A : LabelWindow X L) (p : Perm L) : Measurable (A.pick p) := by
  apply measurable_to_countable'
  intro i
  have he : A.pick p ⁻¹' {i} =
      {x | i ∈ A.labels x} ∩ ⋂ j : L, {x | j ∈ A.labels x → p i ≤ p j} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      have hmem := priorityWinner_mem p (A.labels x) (A.nonempty x)
      rw [show priorityWinner p (A.labels x) (A.nonempty x) = i from h] at hmem
      exact ⟨hmem, (priorityWinner_eq_iff p _ _ hmem).mp h⟩
    · exact fun h ↦ (priorityWinner_eq_iff p _ _ h.1).mpr h.2
  rw [he]
  refine (A.measurable i).inter (MeasurableSet.iInter fun j ↦ ?_)
  by_cases h : p i ≤ p j
  · simp [h]
  · simpa [h,Set.compl_ofPred] using (A.measurable j).compl

def mistakes (A B : LabelWindow X L) (E : Set X) (p : Perm L) : Set X :=
  {x | A.pick p x = B.pick p x} ∆ E

theorem measurable_mistakes (A B : LabelWindow X L) {E : Set X} (hE : MeasurableSet E)
    (p : Perm L) : MeasurableSet (A.mistakes B E p) :=
  (measurableSet_eq_fun (A.measurable_pick p) (B.measurable_pick p)).symmDiff hE

/-- On the equality event, the two windows have small relative symmetric
difference. Off that event, there can be no common label. -/
def GoodPair (A B : LabelWindow X L) (E : Set X) (δ : ℝ) (x : X) : Prop :=
  (x ∈ E → ((A.labels x ∆ B.labels x).card : ℝ) /
    (A.labels x ∪ B.labels x).card ≤ δ) ∧
  (x ∉ E → Disjoint (A.labels x) (B.labels x))

theorem expected_mistakes (A B : LabelWindow X L) {E C : Set X}
    (hE : MeasurableSet E) (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∉ C, A.GoodPair B E δ x) :
    (𝔼 p, μ.real (A.mistakes B E p)) ≤ δ + μ.real C := by
  let f := fun (p : Perm L) ↦ (A.mistakes B E p).indicator (1 : X → ℝ)
  have hi (p : Perm L) : Integrable (f p) μ :=
    (integrable_const _).indicator (A.measurable_mistakes B hE p)
  have hb (x : X) : (𝔼 p, f p x) ≤ δ + C.indicator (1 : X → ℝ) x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      apply Finset.expect_le Finset.univ_nonempty
      intro p _
      by_cases h' : x ∈ A.mistakes B E p <;> simp [f,h'] <;> linarith
    rw [indicator_of_notMem hx, add_zero]
    by_cases hxe : x ∈ E
    · have hr (p : Perm L) : f p x = if A.pick p x = B.pick p x then 0 else 1 := by
        by_cases hp : A.pick p x = B.pick p x <;>
          simp [f,mistakes,Set.mem_symmDiff,hxe,hp]
      simp_rw [hr]
      exact (priorityWinner_mismatch _ _ (A.nonempty x) (B.nonempty x)).trans_le
        ((h x hx).1 hxe)
    · apply Finset.expect_le Finset.univ_nonempty
      intro p _
      have hne : A.pick p x ≠ B.pick p x := by
        intro he
        have ha : A.pick p x ∈ A.labels x := priorityWinner_mem _ _ _
        have hb : B.pick p x ∈ B.labels x := priorityWinner_mem _ _ _
        exact Finset.disjoint_left.mp ((h x hx).2 hxe) ha (he.symm ▸ hb)
      simpa [f,mistakes,Set.indicator,Set.mem_symmDiff,hxe,hne] using hδ
  have he (p : Perm L) : μ.real (A.mistakes B E p) = ∫ x, f p x ∂μ :=
    (integral_indicator_one (A.measurable_mistakes B hE p)).symm
  have hci : Integrable (C.indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hC
  simp_rw [he]
  rw [← int_finite_average f hi]
  refine (integral_mono (integrable_finite_average f hi)
    ((integrable_const δ).add hci) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const δ) hci,integral_indicator_one hC]
  simp

/-- The same ordering is used in every test. -/
theorem choose_priorities [Fintype J] (A B : J → LabelWindow X L) (E C : J → Set X)
    (hE : ∀ j, MeasurableSet (E j)) (hC : ∀ j, MeasurableSet (C j))
    (δ : J → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (h : ∀ j, ∀ x ∉ C j, (A j).GoodPair (B j) (E j) (δ j) x) :
    ∃ p : Perm L, ∀ j, μ.real ((A j).mistakes (B j) (E j) p) ≤
      ∑ i, (δ i + μ.real (C i)) := by
  have he : (𝔼 p, ∑ j, μ.real ((A j).mistakes (B j) (E j) p)) ≤
      ∑ i, (δ i + μ.real (C i)) := by
    rw [Finset.expect_sum_comm]
    exact Finset.sum_le_sum fun j _ ↦ expected_mistakes _ _ (hE j) (hC j) (hδ j) (h j)
  obtain ⟨p,_,hp⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty he
  exact ⟨p,fun j ↦ (Finset.single_le_sum
    (f := fun i ↦ μ.real ((A i).mistakes (B i) (E i) p))
    (fun i _ ↦ measureReal_nonneg) (Finset.mem_univ j)).trans hp⟩

end LabelWindow

end LightMixing
end
end

/-! ## LightMixing.DegreeFolner -/

/-! # Finite Følner windows for abelian groups by polynomial growth of boxes -/

section

noncomputable section

open Filter Finset
open scoped BigOperators Classical symmDiff Topology

namespace LightMixing

variable {G : Type*} [CommGroup G]

private def abelianBox (E : Finset G) (n : ℕ) : Finset G :=
  univ.image fun u : E → Fin (n+1) ↦ ∏ i, i.val ^ (u i).val

private theorem abelianBox_nonempty (E : Finset G) (n : ℕ) : (abelianBox E n).Nonempty :=
  univ_nonempty.image _

private theorem abelianBox_card (E : Finset G) (n : ℕ) :
    (abelianBox E n).card ≤ (n+1) ^ E.card := by
  unfold abelianBox
  refine card_image_le.trans ?_
  simp

private theorem abelianBox_mono (E : Finset G) (n : ℕ) :
    abelianBox E n ⊆ abelianBox E (n+1) := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun i ↦ (u i).castSucc,mem_univ _,rfl⟩

private theorem abelianBox_shift (E : Finset G) (n : ℕ) (g : G) (hg : g ∈ E) :
    (abelianBox E n).image (fun x ↦ x * g) ⊆ abelianBox E (n+1) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  let a : E := ⟨g,hg⟩
  let v := fun i : E ↦ if i = a then (u i).succ else (u i).castSucc
  refine mem_image.mpr ⟨v,mem_univ _,?_⟩
  have he (i : E) : i.val ^ (v i).val =
      i.val ^ (u i).val * if i = a then i.val else 1 := by
    by_cases hi : i = a <;> simp [v, hi, pow_succ]
  simp_rw [he]
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ a)]

private theorem exists_slow_box (E : Finset G) {r : ℝ} (hr : 1 < r) :
    ∃ n, ((abelianBox E (n+1)).card : ℝ) ≤ r * (abelianBox E n).card := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  by_contra! h
  have lower (n : ℕ) : r ^ n ≤ ((abelianBox E n).card : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (card_pos.mpr (abelianBox_nonempty E 0))
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (h n).le
  obtain ⟨m,hm,hlt⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_const_div_const_pow_of_one_lt E.card hr).eventually_lt_const
      (inv_pos.mpr hr0))).exists
  cases m with
  | zero => omega
  | succ n =>
    rw [div_lt_iff₀ (pow_pos hr0 _), pow_succ', inv_mul_cancel_left₀ hr0.ne'] at hlt
    have hu : ((abelianBox E n).card : ℝ) ≤ ((n+1 : ℕ) : ℝ) ^ E.card := by
      exact_mod_cast abelianBox_card E n
    exact (not_lt_of_ge ((lower n).trans hu)) hlt

/-- The given finite translates have simultaneously small relative boundary.
This proof works for arbitrary torsion in the group. -/
theorem abelian_folner_window (E : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ g ∈ E,
      ((F ∆ F.image (fun x ↦ x * g)).card : ℝ) ≤ δ * F.card := by
  obtain ⟨n,hn⟩ := exists_slow_box E (r := 1 + δ / 2) (by linarith)
  let F := abelianBox E n
  refine ⟨F,abelianBox_nonempty _ _,?_⟩
  intro g hg
  let B := F.image (fun x ↦ x * g)
  have hb : B.card = F.card := card_image_of_injective _ (mul_left_injective g)
  have hU : (F ∪ B).card ≤ (abelianBox E (n+1)).card :=
    card_le_card (union_subset (abelianBox_mono _ _) (abelianBox_shift _ _ g hg))
  have hc : (F ∆ B).card + 2 * F.card ≤ 2 * (abelianBox E (n+1)).card := by
    rw [Finset.symmDiff_def]
    have h := card_union_le (F \ B) (B \ F)
    rw [card_sdiff,card_sdiff,inter_comm B F] at h
    have hh := card_union_add_card_inter F B
    have hle := card_le_card (inter_subset_left (s₁ := F) (s₂ := B))
    omega
  have hh : ((F ∆ B).card : ℝ) + 2 * F.card ≤ 2 * (abelianBox E (n+1)).card := by
    exact_mod_cast hc
  change ((F ∆ B).card : ℝ) ≤ δ * F.card
  change _ ≤ (1 + δ / 2) * F.card at hn
  linarith

end LightMixing
end
end

/-! ## LightMixing.Tight -/

/-! # Compactness of couplings with prescribed marginals -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal
namespace LightMixing.Coupling
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y] [PolishSpace X] [PolishSpace Y]
  [BorelSpace X] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem tight (r : I → ProbabilityMeasure (X × Y))
    (hf : ∀ i, (r i : Measure (X × Y)).fst = μ)
    (hs : ∀ i, (r i : Measure (X × Y)).snd = ν) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | ρ ∈ range r} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ)) (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L,hL,hν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν)) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L,hK.prod hL,?_⟩
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have hsub : (K ×ˢ L)ᶜ ⊆ (Prod.fst ⁻¹' Kᶜ) ∪ (Prod.snd ⁻¹' Lᶜ) := by
    intro x hx
    exact not_and_or.mp hx
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.fst_apply hK.isClosed.measurableSet.compl,
      ← Measure.snd_apply hL.isClosed.measurableSet.compl,hf,hs]
  exact (add_le_add (hμ _ rfl) (hν _ rfl)).trans_eq (ENNReal.add_halves ε)

theorem exists_weak_limit (p : Ultrafilter I) (r : I → ProbabilityMeasure (X × Y))
    (hf : ∀ i, (r i : Measure (X × Y)).fst = μ)
    (hs : ∀ i, (r i : Measure (X × Y)).snd = ν) :
    ∃ q : ProbabilityMeasure (X × Y), Tendsto r (p : Filter I) (𝓝 q) := by
  have hc := isCompact_closure_of_isTightMeasureSet (tight r hf hs)
  have he : (p.map r : Filter (ProbabilityMeasure (X × Y))) ≤ 𝓟 (closure (range r)) := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in (p : Filter I), r i ∈ closure (range r)
    exact Eventually.of_forall fun i ↦ subset_closure (mem_range_self i)
  obtain ⟨q,_,hq⟩ := hc.ultrafilter_le_nhds (p.map r) he
  exact ⟨q,hq⟩

theorem limit_marginals {p : Ultrafilter I} {r : I → ProbabilityMeasure (X × Y)}
    (hf : ∀ i, (r i : Measure (X × Y)).fst = μ)
    (hs : ∀ i, (r i : Measure (X × Y)).snd = ν)
    {q : ProbabilityMeasure (X × Y)} (hq : Tendsto r (p : Filter I) (𝓝 q)) :
    (q : Measure (X × Y)).fst = μ ∧ (q : Measure (X × Y)).snd = ν := by
  constructor
  · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous r q hq continuous_fst
    have he (i : I) : (r i).map Prod.fst = ⟨μ,inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hf i)
    simp_rw [he] at ht
    exact congrArg (fun a : ProbabilityMeasure X ↦ (a : Measure X))
      (tendsto_nhds_unique ht tendsto_const_nhds)
  · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous r q hq continuous_snd
    have he (i : I) : (r i).map Prod.snd = ⟨ν,inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hs i)
    simp_rw [he] at ht
    exact congrArg (fun a : ProbabilityMeasure Y ↦ (a : Measure Y))
      (tendsto_nhds_unique ht tendsto_const_nhds)

/-- Weak convergence in a finer compatible topology implies weak convergence
in the original topology. The map here is the identity. -/
theorem weaken {Z : Type*} [MeasurableSpace Z] {a b : TopologicalSpace Z}
    [@BorelSpace Z a _] [@BorelSpace Z b _]
    {l : Filter I} {r : I → ProbabilityMeasure Z} {q : ProbabilityMeasure Z}
    (hle : a ≤ b) (h : Tendsto r l (by letI := a; exact 𝓝 q)) :
    Tendsto r l (by letI := b; exact 𝓝 q) := by
  have ht := @ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Z Z _ _ a
    (by let := a; infer_instance) b (by let := b; infer_instance) I l r q h id
    (continuous_id_of_le hle)
  have he (u : ProbabilityMeasure Z) : u.map id = u :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simp_rw [he] at ht
  exact ht

end LightMixing.Coupling
end
end

/-! ## LightMixing.Rectangle -/

/-! # Rectangle limits on arbitrary standard Borel spaces -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal
namespace LightMixing.Coupling

variable {X Y I : Type*} [m : MeasurableSpace X] [n : MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- For one rectangle refine each Polish topology to make the coordinate
event clopen. Uniqueness identifies the limit with the original one. -/
theorem weak_rect [a : TopologicalSpace X] [b : TopologicalSpace Y]
    [ha : PolishSpace X] [hb : PolishSpace Y] [ma : BorelSpace X] [nb : BorelSpace Y]
    {p : Ultrafilter I} {r : I → ProbabilityMeasure (X × Y)}
    (hf : ∀ i, (r i : Measure (X × Y)).fst = μ)
    (hs : ∀ i, (r i : Measure (X × Y)).snd = ν)
    {q : ProbabilityMeasure (X × Y)} (hq : Tendsto r (p : Filter I) (𝓝 q))
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun i ↦ (r i : Measure (X × Y)) (A ×ˢ B)) (p : Filter I)
      (𝓝 ((q : Measure (X × Y)) (A ×ˢ B))) := by
  have unique (u : ProbabilityMeasure (X × Y)) (hu : Tendsto r (p : Filter I) (𝓝 u)) : u = q :=
    tendsto_nhds_unique hu hq
  obtain ⟨a',ha',haP,haC⟩ := hA.isClopenable
  obtain ⟨b',hb',hbP,hbC⟩ := hB.isClopenable
  have ma' : @BorelSpace X a' m :=
    ⟨ma.measurable_eq.trans (borel_eq_borel_of_le haP ha ha').symm⟩
  have nb' : @BorelSpace Y b' n :=
    ⟨nb.measurable_eq.trans (borel_eq_borel_of_le hbP hb hb').symm⟩
  obtain ⟨q',hq'⟩ := @exists_weak_limit X Y I m n a' b' haP hbP ma' nb' μ ν _ _ p r hf hs
  have hu := weaken (TopologicalSpace.prod_mono ha' hb') hq'
  have he := unique q' hu
  subst q'
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hq'
    (IsClopen.prod haC hbC)
  simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    (ENNReal.continuous_coe.tendsto _).comp ht

/-- A single coupling realizes the simultaneous limits on all rectangles. -/
theorem exists_rect_limit [StandardBorelSpace X] [StandardBorelSpace Y]
    (p : Ultrafilter I) (r : I → Measure (X × Y))
    (hf : ∀ i, (r i).fst = μ) (hs : ∀ i, (r i).snd = ν) :
    ∃ q : Measure (X × Y), q.fst = μ ∧ q.snd = ν ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        Tendsto (fun i ↦ r i (A ×ˢ B)) (p : Filter I) (𝓝 (q (A ×ˢ B))) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  have hp (i : I) : IsProbabilityMeasure (r i) := by
    constructor
    rw [← Measure.fst_univ, hf, measure_univ]
  let s (i : I) : ProbabilityMeasure (X × Y) := ⟨r i,hp i⟩
  obtain ⟨q,hq⟩ := exists_weak_limit p s hf hs
  obtain ⟨hqf,hqs⟩ := limit_marginals (r := s) hf hs hq
  exact ⟨q,hqf,hqs,fun _ _ hA hB ↦ weak_rect (r := s) hf hs hq hA hB⟩

end LightMixing.Coupling
end
end

/-! ## LightMixing.LimitCoupling -/

/-! # Realizing ultrafilter coefficients by self-joinings -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Mixing
variable {G X Y I : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y}

theorem IsJoining.of_rect_limits {p : Ultrafilter I} {r : I → Measure (X × Y)}
    (hr : ∀ i, IsJoining S T (r i)) {q : Measure (X × Y)}
    (hf : q.fst = S.measure) (hs : q.snd = T.measure)
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ r i (A ×ˢ B)) (p : Filter I) (𝓝 (q (A ×ˢ B)))) :
    IsJoining S T q := by
  have hp : IsProbabilityMeasure q := ⟨by rw [← Measure.fst_univ,hf,measure_univ]⟩
  refine ⟨hp,⟨measurable_fst,hf⟩,⟨measurable_snd,hs⟩,?_⟩
  intro g
  have hm : Measurable (S.prodAct T g) :=
    (S.preserves g).measurable.prodMap (T.preserves g).measurable
  refine ⟨hm,?_⟩
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hm (hA.prod hB)]
  have h := ht _ _ ((S.preserves g).measurable hA) ((T.preserves g).measurable hB)
  have he (i : I) : r i ((S.act g ⁻¹' A) ×ˢ (T.act g ⁻¹' B)) = r i (A ×ˢ B) :=
    ((hr i).invariant g).measure_preimage (hA.prod hB).nullMeasurableSet
  simp_rw [he] at h
  exact tendsto_nhds_unique h (ht _ _ hA hB)

theorem System.graph_joining (S : System G X) (g : G) :
    IsJoining S S (S.measure.map fun x ↦ (x,S.act g x)) := by
  let f : FactorMap S S := ⟨S.act g,S.preserves g,fun k ↦ by
    rw [← S.act_mul,← S.act_mul,mul_comm]⟩
  exact f.graph_isJoining

/-- The joint law has the same orientation as the forward Koopman action. -/
structure System.LimitCoupling (S : System G X) (p : Ultrafilter G)
    (q : Measure (X × X)) : Prop where
  joining : IsJoining S S q
  limit : ∀ A B, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ S.measure (A ∩ S.act g ⁻¹' B)) (p : Filter G) (𝓝 (q (A ×ˢ B)))

theorem System.exists_limitCoupling [StandardBorelSpace X] (S : System G X) (p : Ultrafilter G) :
    ∃ q, S.LimitCoupling p q := by
  let r (g : G) := S.measure.map fun x ↦ (x,S.act g x)
  have hr (g : G) : IsJoining S S (r g) := S.graph_joining g
  obtain ⟨q,hf,hs,ht⟩ := LightMixing.Coupling.exists_rect_limit p r
    (μ := S.measure) (ν := S.measure) (fun g ↦ (hr g).fst.map_eq) (fun g ↦ (hr g).snd.map_eq)
  refine ⟨q,IsJoining.of_rect_limits hr hf hs ht,?_⟩
  intro A B hA hB
  have he (g : G) : r g (A ×ˢ B) = S.measure (A ∩ S.act g ⁻¹' B) :=
    Measure.map_apply (measurable_id.prodMk (S.preserves g).measurable) (hA.prod hB)
  simpa only [he] using ht A B hA hB

namespace System.LimitCoupling
variable {p : Ultrafilter G} {q : Measure (X × X)} (h : S.LimitCoupling p q)
include h

theorem real_limit {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (q.real (A ×ˢ B))) := by
  have := h.joining.probability
  exact (ENNReal.tendsto_toReal (measure_ne_top q _)).comp (h.limit _ _ hA hB)

theorem real_rect {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    q.real (A ×ˢ B) = ∫ x in A, S.eventLimit p hB x ∂S.measure :=
  tendsto_nhds_unique (h.real_limit hA hB) (S.tendsto_eventLimit p hA hB)

theorem positive_iff : LightMixing.Packing.RectPositive q S.measure S.measure ↔
    S.IsLightlyMixingAlong p := by
  have := h.joining.probability
  constructor
  · intro hr A B hA hB ha hb
    have hp : 0 < q.real (A ×ˢ B) := ENNReal.toReal_pos
      (hr A B hA hB ha hb).ne' (measure_ne_top _ _)
    obtain ⟨c,hc,hc'⟩ := exists_between hp
    exact ⟨c,hc,((h.real_limit hA hB).eventually (lt_mem_nhds hc')).mono fun _ hx ↦ le_of_lt hx⟩
  · intro hl A B hA hB ha hb
    obtain ⟨c,hc,he⟩ := hl A B hA hB ha hb
    have hp := hc.trans_le (ge_of_tendsto (h.real_limit hA hB) he)
    exact (ENNReal.toReal_pos_iff.mp hp).1

theorem unique {r : Measure (X × X)} (h' : S.LimitCoupling p r) : q = r := by
  have := h.joining.probability
  have := h'.joining.probability
  apply Measure.ext_prod
  exact fun hA hB ↦ tendsto_nhds_unique (h.limit _ _ hA hB) (h'.limit _ _ hA hB)

theorem factor (F : FactorMap S T) :
    T.LimitCoupling p (q.map (Prod.map F.toFun F.toFun)) := by
  refine ⟨h.joining.map F F,?_⟩
  intro A B hA hB
  rw [Measure.map_apply (F.preserves.measurable.prodMap F.preserves.measurable) (hA.prod hB)]
  have hl := h.limit _ _ (F.preserves.measurable hA) (F.preserves.measurable hB)
  have he (g : G) : S.measure ((F.toFun ⁻¹' A) ∩ S.act g ⁻¹' (F.toFun ⁻¹' B)) =
      T.measure (A ∩ T.act g ⁻¹' B) := by
    rw [← F.preserves.measure_preimage (hA.inter ((T.preserves g).measurable hB)).nullMeasurableSet,
      preimage_inter, ← preimage_comp, ← preimage_comp, F.equivariant]
  simp_rw [he] at hl
  exact hl

end System.LimitCoupling
end Mixing
end
end

/-! ## LightMixing.Columns -/

/-! # Restriction and change of density on an observed coupling -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LightMixing.Coupling
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem push_weight (m : Measure X) {F : X → Y} (hF : Measurable F)
    {u : Y → ℝ≥0∞} (hu : Measurable u) :
    (m.withDensity (u ∘ F)).map F = (m.map F).withDensity u := by
  ext A hA
  rw [Measure.map_apply hF hA, withDensity_apply _ (hF hA), withDensity_apply _ hA,
    setLIntegral_map hA hu hF]
  rfl

theorem restrict_weight (m : Measure X) {A : Set X} (hA : MeasurableSet A)
    (u : X → ℝ≥0∞) :
    (m.withDensity u).restrict A = (m.restrict A).withDensity u := by
  ext E hE
  rw [Measure.restrict_apply hE, withDensity_apply _ (hE.inter hA),
    withDensity_apply _ hE,Measure.restrict_restrict hE]

/-- The first-coordinate measure obtained by testing the second coordinate
against a measurable event. -/
def column (q : Measure (X × Y)) (B : Set Y) : Measure X :=
  (q.restrict (Prod.snd ⁻¹' B)).map Prod.fst

theorem column_apply (q : Measure (X × Y)) {A : Set X} (hA : MeasurableSet A) (B : Set Y) :
    column q B A = q (A ×ˢ B) := by
  rw [column,Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA)]
  rfl

theorem column_weight (q : Measure (X × Y)) {B : Set Y} (hB : MeasurableSet B)
    {u : X → ℝ≥0∞} (hu : Measurable u) :
    column (q.withDensity (u ∘ Prod.fst)) B = (column q B).withDensity u := by
  rw [column, restrict_weight _ (measurable_snd hB), push_weight _ measurable_fst hu]
  rfl

theorem column_restrict (q : Measure (X × Y)) {A : Set X} (hA : MeasurableSet A)
    {B : Set Y} (hB : MeasurableSet B) :
    column (q.restrict (Prod.fst ⁻¹' A)) B = (column q B).restrict A := by
  rw [column,column,Measure.restrict_map measurable_fst hA,
    Measure.restrict_restrict (measurable_snd hB),
    Measure.restrict_restrict (measurable_fst hA),inter_comm]

theorem column_map (q : Measure (X × X)) {F : X → Z} (hF : Measurable F)
    {B : Set Z} (hB : MeasurableSet B) :
    column (q.map (Prod.map F F)) B = (column q (F ⁻¹' B)).map F := by
  rw [column,column,Measure.restrict_map (hF.prodMap hF) (measurable_snd hB),
    Measure.map_map measurable_fst (hF.prodMap hF),Measure.map_map hF measurable_fst]
  rfl

end LightMixing.Coupling
end
end

/-! ## LightMixing.Tests -/

/-! # Testing rectangle limits against integrable one-coordinate weights -/

section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace LightMixing.Coupling
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem lower {l : Filter I} [l.NeBot] {s : I → Measure X} {m : Measure X}
    (ht : ∀ A, MeasurableSet A → Tendsto (fun i ↦ s i A) l (𝓝 (m A)))
    {f : X → ℝ≥0∞} (hf : Measurable f) {a : ℝ≥0∞}
    (ha : Tendsto (fun i ↦ ∫⁻ x, f x ∂s i) l (𝓝 a)) :
    (∫⁻ x, f x ∂m) ≤ a := by
  rw [lintegral_eq_iSup_eapprox_lintegral hf]
  apply iSup_le
  intro n
  let g := SimpleFunc.eapprox f n
  have hh : Tendsto (fun i ↦ g.lintegral (s i)) l (𝓝 (g.lintegral m)) := by
    unfold SimpleFunc.lintegral
    apply tendsto_finsetSum
    intro v hv
    obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp hv
    exact ENNReal.Tendsto.const_mul (ht _ (g.measurableSet_fiber _))
      (Or.inr (SimpleFunc.eapprox_lt_top f n x).ne)
  exact le_of_tendsto_of_tendsto hh ha
    (Eventually.of_forall fun _ ↦ lintegral_eapprox_le_lintegral hf n)

private theorem has_limit (p : Ultrafilter I) (u : I → ℝ≥0∞) :
    ∃ a, Tendsto u (p : Filter I) (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds (p.map u)
    (le_principal_iff.mpr univ_mem)
  exact ⟨a,ha⟩

private theorem split (r : Measure (X × Y)) {B : Set Y} (hB : MeasurableSet B)
    (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂column r B) + (∫⁻ x, f x ∂column r Bᶜ) = ∫⁻ x, f x ∂r.fst := by
  have he : column r B + column r Bᶜ = r.fst := by
    unfold column
    rw [← Measure.map_add _ _ measurable_fst, preimage_compl,
      Measure.restrict_add_restrict_compl (measurable_snd hB)]
    rfl
  rw [← lintegral_add_measure,he]

/-- The complementary test controls the upper limit, with no uniform bound
on the fixed weight. -/
theorem test_column {p : Ultrafilter I} {r : I → Measure (X × Y)} {q : Measure (X × Y)}
    (hm : ∀ i, (r i).fst = q.fst)
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ r i (A ×ˢ B)) (p : Filter I) (𝓝 (q (A ×ˢ B))))
    {B : Set Y} (hB : MeasurableSet B) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ x, f x ∂q.fst) ≠ ⊤) :
    Tendsto (fun i ↦ ∫⁻ x, f x ∂column (r i) B) (p : Filter I)
      (𝓝 (∫⁻ x, f x ∂column q B)) := by
  have hc (D : Set Y) (hD : MeasurableSet D) (A : Set X) (hA : MeasurableSet A) :
      Tendsto (fun i ↦ column (r i) D A) (p : Filter I) (𝓝 (column q D A)) := by
    simp_rw [column_apply _ hA]
    exact ht _ _ hA hD
  obtain ⟨a,ha⟩ := has_limit p (fun i ↦ ∫⁻ x, f x ∂column (r i) B)
  obtain ⟨b,hb⟩ := has_limit p (fun i ↦ ∫⁻ x, f x ∂column (r i) Bᶜ)
  have hl := lower (hc _ hB) hf ha
  have hr := lower (hc _ hB.compl) hf hb
  have he : a + b = ∫⁻ x, f x ∂q.fst := by
    apply tendsto_nhds_unique (ha.add hb)
    simp_rw [split _ hB f,hm]
    exact tendsto_const_nhds
  have htop : (∫⁻ x, f x ∂column q Bᶜ) ≠ ⊤ := by
    rw [← split q hB f] at hfin
    exact (ENNReal.add_ne_top.mp hfin).2
  have hae : (∫⁻ x, f x ∂column q B) = a := by
    apply le_antisymm hl
    apply (ENNReal.add_le_add_iff_left htop).mp
    rw [add_comm, add_comm _ (∫⁻ x, f x ∂column q B), split q hB f, ← he]
    exact add_le_add le_rfl hr
  rw [hae]
  exact ha

end LightMixing.Coupling
end
end

/-! ## LightMixing.TestWeight -/

/-! # Testing a weighted pushforward against an event -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace LightMixing.Coupling
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The test against the swapped measure uses the same column operation. -/
theorem vertical_integral (r : Measure (Y × Y)) {B : Set Y} (hB : MeasurableSet B)
    {v : Y → ℝ≥0∞} (hv : Measurable v) :
    (r.withDensity (v ∘ Prod.snd)) (Prod.fst ⁻¹' B) =
      ∫⁻ y, v y ∂column (r.map Prod.swap) B := by
  rw [column, Measure.restrict_map measurable_swap (measurable_snd hB),
    Measure.map_map measurable_fst measurable_swap, lintegral_map hv
      (measurable_fst.comp measurable_swap), withDensity_apply _ (measurable_fst hB)]
  rfl

theorem test_eq {q : Measure (X × X)} {F : X → Y} (hF : Measurable F)
    {A : Set X} (hA : MeasurableSet A)
    {u : X → ℝ≥0∞} (hu : Measurable u) {v : Y → ℝ≥0∞} (hv : Measurable v)
    (he : ((q.withDensity (u ∘ Prod.fst)).restrict (Prod.snd ⁻¹' A)).map (Prod.map F F) =
        (q.map (Prod.map F F)).withDensity (v ∘ Prod.snd))
    {B : Set Y} (hB : MeasurableSet B) :
    (∫⁻ x in F ⁻¹' B, u x ∂column q A) =
      ∫⁻ y, v y ∂column ((q.map (Prod.map F F)).map Prod.swap) B := by
  rw [← vertical_integral _ hB hv, ← he,
    Measure.map_apply (hF.prodMap hF) (measurable_fst hB),
    ← withDensity_apply _ (hF hB),← column_weight q hA hu,
    column,Measure.map_apply measurable_fst (hF hB)]
  rfl

theorem test_weight_eq {q : Measure (X × X)} {F : X → Y} (hF : Measurable F)
    {A : Set X} (hA : MeasurableSet A)
    {u : X → ℝ≥0∞} (hu : Measurable u) {v : Y → ℝ≥0∞} (hv : Measurable v)
    (he : ((q.withDensity (u ∘ Prod.fst)).restrict (Prod.snd ⁻¹' A)).map (Prod.map F F) =
        (q.map (Prod.map F F)).withDensity (v ∘ Prod.snd))
    {w : Y × Y → ℝ≥0∞} (hw : Measurable w)
    {B : Set Y} (hB : MeasurableSet B) :
    (∫⁻ x in F ⁻¹' B, u x ∂column (q.withDensity (w ∘ Prod.map F F)) A) =
      ∫⁻ y, v y ∂column (((q.map (Prod.map F F)).withDensity w).map Prod.swap) B := by
  have hm := hF.prodMap hF
  rw [← push_weight q hm hw]
  apply test_eq hF hA hu hv _ hB
  rw [← withDensity_mul _ (hw.comp hm) (hu.comp measurable_fst),mul_comm,
    withDensity_mul _ (hu.comp measurable_fst) (hw.comp hm),
    restrict_weight _ (measurable_snd hA), push_weight _ hm hw,he,push_weight _ hm hw,
    ← withDensity_mul _ (hv.comp measurable_snd) hw,mul_comm,
    withDensity_mul _ hw (hv.comp measurable_snd)]

theorem product_column (m : Measure Y) [IsFiniteMeasure m] {B : Set Y}
    (hB : MeasurableSet B) :
    column ((m.prod m).map Prod.swap) B = (m B) • m := by
  ext A hA
  rw [column_apply _ hA,Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from Set.ext fun _ ↦ and_comm,
    Measure.prod_prod, Measure.smul_apply,smul_eq_mul]

end LightMixing.Coupling
end
end

/-! ## LightMixing.Balance -/

/-! # Passage of simultaneous integral identities to the limit -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace LightMixing.Coupling
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem column_univ (q : Measure (Y × Y)) : column q univ = q.fst := by
  rw [column,preimage_univ,Measure.restrict_univ]
  rfl

theorem column_le (q : Measure (X × X)) (A : Set X) : column q A ≤ q.fst :=
  Measure.map_mono Measure.restrict_le_self measurable_fst

theorem test_restrict {p : Ultrafilter I} {r : I → Measure (X × X)} {q : Measure (X × X)}
    (hm : ∀ i, (r i).fst = q.fst)
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ r i (A ×ˢ B)) (p : Filter I) (𝓝 (q (A ×ˢ B))))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {u : X → ℝ≥0∞} (hu : Measurable u) (hf : (∫⁻ x, u x ∂q.fst) ≠ ⊤) :
    Tendsto (fun i ↦ ∫⁻ x in B, u x ∂column (r i) A) (p : Filter I)
      (𝓝 (∫⁻ x in B, u x ∂column q A)) := by
  have hfi : (∫⁻ x, B.indicator u x ∂q.fst) ≠ ⊤ := by
    rw [lintegral_indicator hB]
    exact ne_top_of_le_ne_top hf (lintegral_mono' Measure.restrict_le_self le_rfl)
  simpa only [lintegral_indicator hB] using test_column hm ht hA (hu.indicator hB) hfi

def AdmissibleTest (q : Measure (X × X)) (F : X → Y) (A : Set X) (u : X → ℝ≥0∞) : Prop :=
  MeasurableSet A ∧ Measurable u ∧ (∫⁻ x, u x ∂q.fst) ≠ ⊤ ∧
  ∃ v : Y → ℝ≥0∞, Measurable v ∧
    ((q.withDensity (u ∘ Prod.fst)).restrict (Prod.snd ⁻¹' A)).map (Prod.map F F) =
      (q.map (Prod.map F F)).withDensity (v ∘ Prod.snd)

def Balanced (q Q : Measure (X × X)) (F : X → Y) (ν : Measure Y) : Prop :=
  ∀ (A : Set X) (u : X → ℝ≥0∞), AdmissibleTest q F A u →
    ∀ B, MeasurableSet B →
      (∫⁻ x in F ⁻¹' B, u x ∂column Q A) = ν B * ∫⁻ x, u x ∂column q A

/-- A common limit for all tests, before imposing invariance. -/
theorem balanced_of_weights {l : Ultrafilter I} {q Q : Measure (X × X)}
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : X → Y} (hF : Measurable F)
    (hf : Q.fst = q.fst)
    (hs : (q.map (Prod.map F F)).snd = ν)
    {w : I → Y × Y → ℝ≥0∞} (hw : ∀ i, Measurable (w i))
    {γ : I → Measure (X × X)} (hg : ∀ i, γ i = q.withDensity (w i ∘ Prod.map F F))
    (hm : ∀ i, (γ i).fst = Q.fst)
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ γ i (A ×ˢ B)) (l : Filter I) (𝓝 (Q (A ×ˢ B))))
    (hn : ∀ i, ((q.map (Prod.map F F)).withDensity (w i)).snd = ν)
    (hp : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ ((q.map (Prod.map F F)).withDensity (w i)) (A ×ˢ B))
        (l : Filter I) (𝓝 ((ν.prod ν) (A ×ˢ B)))) :
    Balanced q Q F ν := by
  intro A u h B hB
  obtain ⟨hA,hu,hfin,v,hv,he⟩ := h
  have htot := test_eq hF hA hu hv he MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,column_univ,Measure.fst_map_swap,hs] at htot
  have hfv : (∫⁻ y, v y ∂ν) ≠ ⊤ := by
    rw [← htot]
    exact ne_top_of_le_ne_top hfin (lintegral_mono' (column_le q A) le_rfl)
  let r (i : I) := ((q.map (Prod.map F F)).withDensity (w i)).map Prod.swap
  let R := (ν.prod ν).map Prod.swap
  have hr : R.fst = ν := by unfold R; rw [Measure.fst_map_swap,Measure.snd_prod]
  have h₁ (i : I) : (r i).fst = R.fst := by
    unfold r
    rw [Measure.fst_map_swap,hn,hr]
  have h₂ (C D : Set Y) (hC : MeasurableSet C) (hD : MeasurableSet D) :
      Tendsto (fun i ↦ r i (C ×ˢ D)) (l : Filter I) (𝓝 (R (C ×ˢ D))) := by
    unfold r R
    simp_rw [Measure.map_apply measurable_swap (hC.prod hD),
      show Prod.swap ⁻¹' (C ×ˢ D) = D ×ˢ C from Set.ext fun _ ↦ and_comm]
    exact hp _ _ hD hC
  have hleft := test_restrict hm ht hA (hF hB) hu (by rw [hf]; exact hfin)
  have hright := test_column h₁ h₂ hB hv (by rw [hr]; exact hfv)
  have hi (i : I) : (∫⁻ x in F ⁻¹' B, u x ∂column (γ i) A) =
      ∫⁻ y, v y ∂column (r i) B := by
    rw [hg]
    exact test_weight_eq hF hA hu hv he (hw i) hB
  simp_rw [hi] at hleft
  refine (tendsto_nhds_unique hleft hright).trans ?_
  unfold R
  rw [product_column _ hB,lintegral_smul_measure,smul_eq_mul,htot]

end LightMixing.Coupling
end
end

/-! ## LightMixing.Projection -/

/-! # Lifting a change of measure from a factor -/

section
noncomputable section
open MeasureTheory Set Filter LightMixing.Coupling
open scoped Topology ENNReal
namespace Mixing.System.LimitCoupling
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {p : Ultrafilter G}
  {q : Measure (X × X)} (h : S.LimitCoupling p q)
include h

theorem swap : S.LimitCoupling (inverseUltrafilter p) (q.map Prod.swap) := by
  have := h.joining.probability
  refine ⟨h.joining.swap,?_⟩
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from Set.ext fun _ ↦ and_comm]
  have hl := S.tendsto_eventLimit (inverseUltrafilter p) hA hB
  rw [← S.setIntegral_eventLimit_flip p hB hA, ← h.real_rect hB hA] at hl
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.tendsto_ofReal hl

theorem column_eq {B : Set X} (hB : MeasurableSet B) :
    column q B = S.measure.withDensity (fun x ↦ ENNReal.ofReal (S.eventLimit p hB x)) := by
  have := h.joining.probability
  ext A hA
  rw [column_apply q hA, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    (S.integrable_eventLimit p hB).integrableOn (ae_restrict_of_ae (S.eventLimit_nonneg p hB)),
    ← h.real_rect hA hB, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem column_factor (F : FactorMap S T) {B : Set Y} (hB : MeasurableSet B) :
    column q (F.toFun ⁻¹' B) = S.measure.withDensity
      ((fun y ↦ ENNReal.ofReal (T.eventLimit p hB y)) ∘ F.toFun) := by
  rw [h.column_eq (F.preserves.measurable hB)]
  apply withDensity_congr_ae
  filter_upwards [F.eventLimit_comp p hB] with x hx using congrArg ENNReal.ofReal hx

/-- Observing both endpoints after restricting the first is equivalent to
weighting the observed coupling by the conditional probability of the event. -/
theorem project_restriction (F : FactorMap S T) {A : Set X} (hA : MeasurableSet A) :
    ∃ u : Y → ℝ≥0∞, Measurable u ∧ T.measure.withDensity u = (S.measure.restrict A).map F.toFun ∧
      (q.restrict (Prod.fst ⁻¹' A)).map (Prod.map F.toFun F.toFun) =
        (q.map (Prod.map F.toFun F.toFun)).withDensity (u ∘ Prod.fst) := by
  let ρ := (S.measure.restrict A).map F.toFun
  have hρ : ρ ≪ T.measure := by
    rw [← F.preserves.map_eq]
    exact Measure.absolutelyContinuous_restrict.map F.preserves.measurable
  let u := ρ.rnDeriv T.measure
  have hu : Measurable u := Measure.measurable_rnDeriv _ _
  have he : T.measure.withDensity u = ρ := Measure.withDensity_rnDeriv_eq _ _ hρ
  refine ⟨u,hu,he,?_⟩
  have := h.joining.probability
  apply Measure.ext_prod
  intro C D hC hD
  rw [← column_apply _ hC, ← column_apply _ hC]
  refine congrArg (fun m : Measure Y ↦ m C) ?_
  have hd : Measurable (fun y ↦ ENNReal.ofReal (T.eventLimit p hD y)) :=
    (T.measurable_eventLimit p hD).ennreal_ofReal
  rw [column_map _ F.preserves.measurable hD, column_restrict q hA (F.preserves.measurable hD),
      h.column_factor F hD, restrict_weight _ hA, push_weight _ F.preserves.measurable hd,
      column_weight _ hD hu, (h.factor F).column_eq hD, ← withDensity_mul _ hd hu,
      mul_comm, withDensity_mul _ hu hd, he]

end Mixing.System.LimitCoupling
end
end

/-! ## LightMixing.Weighted -/

/-! # Exact weighted marginals for the ambient system (Lemma 2.7) -/

section
noncomputable section
open MeasureTheory Set Filter LightMixing.Coupling
open scoped Topology ENNReal
namespace Mixing.System.LimitCoupling
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {p : Ultrafilter G}
  {q : Measure (X × X)} (h : S.LimitCoupling p q) (F : FactorMap S T)
include h

theorem fst_lift {w : Y × Y → ℝ≥0∞} (hw : Measurable w)
    (hf : ((q.map (Prod.map F.toFun F.toFun)).withDensity w).fst = T.measure) :
    (q.withDensity (w ∘ Prod.map F.toFun F.toFun)).fst = S.measure := by
  ext A hA
  obtain ⟨u,hu,he,hp⟩ := h.project_restriction F hA
  have hm := F.preserves.measurable.prodMap F.preserves.measurable
  have hm' : Measurable (u ∘ (Prod.fst : Y × Y → Y)) := hu.comp measurable_fst
  rw [Measure.fst_apply hA,withDensity_apply _ (measurable_fst hA)]
  simp only [Function.comp_def]
  rw [← lintegral_map hw hm, hp, lintegral_withDensity_eq_lintegral_mul _ hm' hw, mul_comm,
    ← lintegral_withDensity_eq_lintegral_mul _ hw hm']
  change (∫⁻ x, u (Prod.fst x) ∂((q.map (Prod.map F.toFun F.toFun)).withDensity w)) = _
  rw [← lintegral_map hu measurable_fst]
  change (∫⁻ x, u x ∂((q.map (Prod.map F.toFun F.toFun)).withDensity w).fst) = _
  rw [hf, ← Measure.restrict_univ (μ := T.measure), ← withDensity_apply _ MeasurableSet.univ,
      he, Measure.map_apply F.preserves.measurable MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]

theorem snd_lift {w : Y × Y → ℝ≥0∞} (hw : Measurable w)
    (hs : ((q.map (Prod.map F.toFun F.toFun)).withDensity w).snd = T.measure) :
    (q.withDensity (w ∘ Prod.map F.toFun F.toFun)).snd = S.measure := by
  let f := Prod.map F.toFun F.toFun
  have hm : Measurable f := F.preserves.measurable.prodMap F.preserves.measurable
  have he : (q.map Prod.swap).map f = (q.map f).map Prod.swap := by
    rw [Measure.map_map hm measurable_swap,Measure.map_map measurable_swap hm]
    rfl
  have hu : (((q.map Prod.swap).map f).withDensity (w ∘ Prod.swap)).fst = T.measure := by
    rw [he,← push_weight _ measurable_swap (hw.comp measurable_swap)]
    change ((Measure.map Prod.swap ((q.map f).withDensity w))).fst = _
    rw [Measure.fst_map_swap]
    exact hs
  have hx := h.swap.fst_lift F (hw.comp measurable_swap) hu
  rw [← push_weight _ measurable_swap ((hw.comp measurable_swap).comp hm),
    Measure.fst_map_swap] at hx
  exact hx

end Mixing.System.LimitCoupling
end
end

/-! ## LightMixing.WeightedLimit -/

/-! # Changing the coupling while preserving null rectangles -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Mixing.System.LimitCoupling
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] {S : System G X} {T : System G Y}
  {p : Ultrafilter G} {q : Measure (X × X)} (h : S.LimitCoupling p q)
  (F : FactorMap S T)

include h in
theorem exists_weighted_sequence (hl : T.IsLightlyMixingAlong p) :
    ∃ (w : ℕ → Y × Y → ℝ≥0∞) (γ : ℕ → Measure (X × X)),
      (∀ n, Measurable (w n) ∧ γ n = q.withDensity (w n ∘ Prod.map F.toFun F.toFun) ∧
        γ n ≪ q ∧ (γ n).fst = S.measure ∧ (γ n).snd = S.measure) ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ (γ n).real ((F.toFun ⁻¹' A) ×ˢ (F.toFun ⁻¹' B)))
          atTop (𝓝 (T.measure.real A * T.measure.real B)) := by
  have hr := h.factor F
  let f := Prod.map F.toFun F.toFun
  have hm : Measurable f := F.preserves.measurable.prodMap F.preserves.measurable
  obtain ⟨w,θ,hθ,ht⟩ := LightMixing.lemma2_6 (r := q.map f)
    (ν := T.measure) hr.joining.fst.map_eq hr.joining.snd.map_eq (hr.positive_iff.mpr hl)
  let γ (n : ℕ) := q.withDensity (w n ∘ f)
  refine ⟨w,γ,?_,?_⟩
  · intro n
    obtain ⟨hw,_,_,_,he,hf,hs⟩ := hθ n
    rw [← he] at hf hs
    exact ⟨hw,rfl,withDensity_absolutelyContinuous _ _,h.fst_lift F hw hf,h.snd_lift F hw hs⟩
  · intro A B ha hb
    have he (n : ℕ) : (γ n).real ((F.toFun ⁻¹' A) ×ˢ (F.toFun ⁻¹' B)) = (θ n).real (A ×ˢ B) := by
      obtain ⟨hw,_,_,_,he,_⟩ := hθ n
      rw [← he, ← LightMixing.Coupling.push_weight q hm hw, Measure.real_def,
        Measure.real_def,Measure.map_apply hm (ha.prod hb)]
      rfl
    simp_rw [he,← measureReal_prod_prod]
    exact ht A B ha hb

include h in
/-- Before making the operator equivariant, the cluster limit already has
the original zero rectangles and the product projection on the factor. -/
theorem exists_product_lift [StandardBorelSpace X] (hl : T.IsLightlyMixingAlong p) :
    ∃ Q : Measure (X × X), Q.fst = S.measure ∧ Q.snd = S.measure ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → q (A ×ˢ B) = 0 → Q (A ×ˢ B) = 0) ∧
      Q.map (Prod.map F.toFun F.toFun) = T.measure.prod T.measure := by
  obtain ⟨w,γ,hγ,ht⟩ := h.exists_weighted_sequence F hl
  obtain ⟨l,hl'⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨Q,hf,hs,hQ⟩ := LightMixing.Coupling.exists_rect_limit l γ
    (μ := S.measure) (ν := S.measure) (fun n ↦ (hγ n).2.2.2.1) (fun n ↦ (hγ n).2.2.2.2)
  have : IsProbabilityMeasure Q := ⟨by rw [← Measure.fst_univ,hf,measure_univ]⟩
  refine ⟨Q,hf,hs,?_,?_⟩
  · intro A B hA hB hz
    exact tendsto_nhds_unique (hQ A B hA hB) (tendsto_const_nhds.congr
      (fun n ↦ ((hγ n).2.2.1 hz).symm))
  · apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply (F.preserves.measurable.prodMap F.preserves.measurable) (hA.prod hB)]
    have he := ht A B hA hB
    rw [← measureReal_prod_prod] at he
    have hu := ENNReal.tendsto_ofReal (he.mono_left hl')
    have hp (n : ℕ) : IsProbabilityMeasure (γ n) :=
      ⟨by rw [← Measure.fst_univ,(hγ n).2.2.2.1,measure_univ]⟩
    simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
    exact tendsto_nhds_unique (hQ _ _ (F.preserves.measurable hA) (F.preserves.measurable hB)) hu

end Mixing.System.LimitCoupling
end
end

/-! ## LightMixing.Product -/

/-! # Tensor identity for limits of independent factors -/

section
noncomputable section
open MeasureTheory Filter Set LightMixing.Coupling
open scoped ENNReal Topology

namespace Mixing
variable {G X W Z : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {S : System G X} {R : System G W} {T : System G Z}
  {p : Ultrafilter G}

def System.weight (S : System G X) (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) :
    X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (S.eventLimit p hA x)

theorem System.weight_measurable (S : System G X) (p : Ultrafilter G)
    {A : Set X} (hA : MeasurableSet A) : Measurable (S.weight p hA) :=
  (S.measurable_eventLimit p hA).ennreal_ofReal

theorem System.LimitCoupling.weight_rect {q : Measure (X × X)} (h : S.LimitCoupling p q)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in A, S.weight p hB x ∂S.measure) = q (A ×ˢ B) := by
  rw [← withDensity_apply _ hA,← column_apply q hA,h.column_eq hB]
  rfl

theorem FactorMap.weight_comp (F : FactorMap S T) (p : Ultrafilter G)
    {A : Set Z} (hA : MeasurableSet A) :
    S.weight p (F.preserves.measurable hA) =ᵐ[S.measure] T.weight p hA ∘ F.toFun := by
  filter_upwards [F.eventLimit_comp p hA] with x hx using congrArg ENNReal.ofReal hx

/-- Product limits on event coefficients for the same ultrafilter. -/
theorem product_coefficient {q : Measure ((W × Z) × (W × Z))}
    {r : Measure (W × W)} {s : Measure (Z × Z)}
    (hq : (product_isJoining R T).system.LimitCoupling p q)
    (hr : R.LimitCoupling p r) (hs : T.LimitCoupling p s)
    {A C : Set W} {B D : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    q ((A ×ˢ B) ×ˢ (C ×ˢ D)) = r (A ×ˢ C) * s (B ×ˢ D) := by
  have h := hq.limit _ _ (hA.prod hB) (hC.prod hD)
  have he (g : G) : (product_isJoining R T).system.measure
      ((A ×ˢ B) ∩ (product_isJoining R T).system.act g ⁻¹' (C ×ˢ D)) =
      R.measure (A ∩ R.act g ⁻¹' C) * T.measure (B ∩ T.act g ⁻¹' D) := by
    rw [← Measure.prod_prod]
    change R.measure.prod T.measure _ = _
    congr 1
    ext x
    exact and_and_and_comm
  simp_rw [he] at h
  have := hr.joining.probability
  have := hs.joining.probability
  have hmul := ENNReal.tendsto_ofReal ((hr.real_limit hA hC).mul (hs.real_limit hB hD))
  simp only [Measure.real_def,← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at hmul
  exact tendsto_nhds_unique h hmul

theorem weight_product [StandardBorelSpace W] [StandardBorelSpace Z]
    (R : System G W) (T : System G Z) (p : Ultrafilter G) {C : Set W} {D : Set Z}
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    (product_isJoining R T).system.weight p (hC.prod hD) =ᵐ[R.measure.prod T.measure]
      (fun x ↦ R.weight p hC x.1 * T.weight p hD x.2) := by
  obtain ⟨q,hq⟩ := (product_isJoining R T).system.exists_limitCoupling p
  obtain ⟨r,hr⟩ := R.exists_limitCoupling p
  obtain ⟨s,hs⟩ := T.exists_limitCoupling p
  have h₁ := R.weight_measurable p hC
  have h₂ := T.weight_measurable p hD
  have h₃ := (product_isJoining R T).system.weight_measurable p (hC.prod hD)
  apply (withDensity_eq_iff_of_sigmaFinite h₃.aemeasurable
    ((h₁.comp measurable_fst).mul (h₂.comp measurable_snd)).aemeasurable).mp
  have := hq.joining.probability
  change (product_isJoining R T).system.measure.withDensity _ = _
  rw [show (product_isJoining R T).system.measure.withDensity
      ((product_isJoining R T).system.weight p (hC.prod hD)) = column q (C ×ˢ D)
      from (hq.column_eq (hC.prod hD)).symm]
  have : IsFiniteMeasure (column q (C ×ˢ D)) := by unfold column; infer_instance
  apply Measure.ext_prod
  intro A B hA hB
  rw [column_apply q (hA.prod hB),product_coefficient hq hr hs hA hB hC hD,
      withDensity_apply _ (hA.prod hB), ← Measure.prod_restrict]
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [lintegral_prod_mul (μ := R.measure.restrict A) (ν := T.measure.restrict B)
      h₁.aemeasurable h₂.aemeasurable,
      hr.weight_rect hA hC, hs.weight_rect hB hD]

end Mixing
end
end

/-! ## LightMixing.Independent -/

/-! # The density identity for two independent factors

Restrict the first endpoint of a limiting coupling to an event in W and
the second to an arbitrary event. On Z² the projected density depends
only on the second endpoint. This is the intertwining calculation tested
on indicators. -/

section
noncomputable section
open Filter MeasureTheory Set LightMixing.Coupling
open scoped ENNReal Topology

namespace Mixing
variable {G X W Z : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {S : System G X} {R : System G W} {T : System G Z}
  {p : Ultrafilter G} {q : Measure (X × X)}
  (K : FactorMap S R) (F : FactorMap S T)

/-- Independence in terms of the pair map. -/
def IndependentFactors : Prop :=
  S.measure.map (fun x ↦ (K.toFun x,F.toFun x)) = R.measure.prod T.measure

def IndependentFactors.pair (hi : IndependentFactors K F) :
    FactorMap S (product_isJoining R T).system where
  toFun x := (K.toFun x,F.toFun x)
  preserves := ⟨K.preserves.measurable.prodMk F.preserves.measurable,hi⟩
  equivariant g := by
    funext x
    exact Prod.ext (congrFun (K.equivariant g) x) (congrFun (F.equivariant g) x)

variable [StandardBorelSpace W] [StandardBorelSpace Z]

theorem IndependentFactors.weight (hi : IndependentFactors K F) (p : Ultrafilter G)
    {C : Set W} {D : Set Z} (hC : MeasurableSet C) (hD : MeasurableSet D) :
    S.weight p ((K.preserves.measurable hC).inter (F.preserves.measurable hD)) =ᵐ[S.measure]
      (R.weight p hC ∘ K.toFun) * (T.weight p hD ∘ F.toFun) := by
  let L := hi.pair K F
  exact (L.weight_comp p (hC.prod hD)).trans
    (L.preserves.quasiMeasurePreserving.ae_eq_comp (weight_product R T p hC hD))

/-- Restrict on W upstairs, project both endpoints onto Z. -/
theorem IndependentFactors.restricted_column (hi : IndependentFactors K F)
    (hq : S.LimitCoupling p q)
    {C : Set W} {D : Set Z} (hC : MeasurableSet C) (hD : MeasurableSet D) :
    column q ((K.toFun ⁻¹' C) ∩ (F.toFun ⁻¹' D)) =
      (S.measure.withDensity (R.weight p hC ∘ K.toFun)).withDensity (T.weight p hD ∘ F.toFun) := by
  rw [hq.column_eq ((K.preserves.measurable hC).inter (F.preserves.measurable hD)),
    ← withDensity_mul _ ((R.weight_measurable p hC).comp K.preserves.measurable)
      ((T.weight_measurable p hD).comp F.preserves.measurable)]
  exact withDensity_congr_ae (hi.weight K F p hC hD)

theorem IndependentFactors.project_weight (hi : IndependentFactors K F)
    (hq : S.LimitCoupling p q)
    {A : Set X} {C : Set W} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ∃ u : Z → ℝ≥0∞, Measurable u ∧
      (q.restrict (A ×ˢ (K.toFun ⁻¹' C))).map (Prod.map F.toFun F.toFun) =
        (q.map (Prod.map F.toFun F.toFun)).withDensity (u ∘ Prod.fst) := by
  let m := S.measure.withDensity (R.weight p hC ∘ K.toFun)
  have := hq.joining.probability
  have hm : m = column q (K.toFun ⁻¹' C) := (hq.column_factor K hC).symm
  have : IsFiniteMeasure m := by rw [hm]; unfold column; infer_instance
  let ρ := (m.restrict A).map F.toFun
  have hρ : ρ ≪ T.measure := by
    rw [← F.preserves.map_eq]
    exact (Measure.absolutelyContinuous_restrict.trans
      (withDensity_absolutelyContinuous _ _)).map F.preserves.measurable
  let u := ρ.rnDeriv T.measure
  have hu : Measurable u := Measure.measurable_rnDeriv _ _
  have he : T.measure.withDensity u = ρ := Measure.withDensity_rnDeriv_eq _ _ hρ
  refine ⟨u,hu,?_⟩
  apply Measure.ext_prod
  intro E D hE hD
  rw [← column_apply _ hE,← column_apply _ hE]
  refine congrArg (fun a : Measure Z ↦ a E) ?_
  have hc := K.preserves.measurable hC
  have hd := F.preserves.measurable hD
  have hr : column (q.restrict (A ×ˢ (K.toFun ⁻¹' C))) (F.toFun ⁻¹' D) =
      (column q ((K.toFun ⁻¹' C) ∩ (F.toFun ⁻¹' D))).restrict A := by
    rw [column,column,Measure.restrict_map measurable_fst hA,
        Measure.restrict_restrict (measurable_snd hd),
        Measure.restrict_restrict (measurable_fst hA)]
    congr 2
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_prod]
    tauto
  have hd' := T.weight_measurable p hD
  have hcol : column (q.map (Prod.map F.toFun F.toFun)) D =
      T.measure.withDensity (T.weight p hD) := (hq.factor F).column_eq hD
  rw [column_map _ F.preserves.measurable hD, hr, hi.restricted_column K F hq hC hD,
    restrict_weight _ hA, push_weight _ F.preserves.measurable hd', column_weight _ hD hu,
    hcol, ← withDensity_mul _ hd' hu, mul_comm,withDensity_mul _ hu hd',he]

end Mixing
end
end

/-! ## LightMixing.Cross -/

/-! # Conditioning the first and second coordinates of a limiting joining -/

section
noncomputable section
open Filter MeasureTheory Set LightMixing.Coupling
open scoped ENNReal Topology

namespace Mixing
variable {G V X W Z : Type*} [CommGroup G] [MeasurableSpace V] [MeasurableSpace X]
  [MeasurableSpace W] [MeasurableSpace Z] {L : System G V} {S : System G X}
  {R : System G W} {T : System G Z} {p : Ultrafilter G} {r : Measure (V × V)}
  {q : Measure (X × X)}
  (E : FactorMap L S) (K : FactorMap L R) (F : FactorMap S T)

theorem System.LimitCoupling.restrict_extension
    (hr : L.LimitCoupling p r) (hq : S.LimitCoupling p q)
    {C : Set V} (hC : MeasurableSet C)
    {u : X → ℝ≥0∞} (hu : Measurable u)
    (he : S.measure.withDensity u = (L.measure.restrict C).map E.toFun)
    {A : Set X} (hA : MeasurableSet A) :
    (r.restrict (C ×ˢ (E.toFun ⁻¹' A))).map (Prod.map E.toFun E.toFun) =
      (q.withDensity (u ∘ Prod.fst)).restrict (Prod.snd ⁻¹' A) := by
  obtain ⟨v,hv,hv',hm⟩ := hr.project_restriction E hC
  have heq := (withDensity_eq_iff_of_sigmaFinite hv.aemeasurable hu.aemeasurable).mp
    (hv'.trans he.symm)
  have hcomp : (v ∘ Prod.fst) =ᵐ[q] (u ∘ Prod.fst) :=
    hq.joining.fst.quasiMeasurePreserving.ae_eq_comp heq
  rw [(hr.factor E).unique hq,withDensity_congr_ae hcomp] at hm
  rw [← hm,Measure.restrict_map (E.preserves.measurable.prodMap E.preserves.measurable)
    (measurable_snd hA),Measure.restrict_restrict
      ((E.preserves.measurable.prodMap E.preserves.measurable) (measurable_snd hA)),inter_comm]
  rfl

theorem IndependentFactors.project_weight_snd [StandardBorelSpace W] [StandardBorelSpace Z]
    (J : FactorMap L T) (hi : IndependentFactors K J)
    (hr : L.LimitCoupling p r) {A : Set V} {C : Set W}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ∃ v : Z → ℝ≥0∞, Measurable v ∧
      (r.restrict ((K.toFun ⁻¹' C) ×ˢ A)).map (Prod.map J.toFun J.toFun) =
        (r.map (Prod.map J.toFun J.toFun)).withDensity (v ∘ Prod.snd) := by
  obtain ⟨v,hv,he⟩ := hi.project_weight K J hr.swap hA hC
  refine ⟨v,hv,?_⟩
  let f := Prod.map J.toFun J.toFun
  have hf : Measurable f := J.preserves.measurable.prodMap J.preserves.measurable
  have hswap : (r.map Prod.swap).map f = (r.map f).map Prod.swap := by
    rw [Measure.map_map hf measurable_swap,Measure.map_map measurable_swap hf]
    rfl
  have hmap (m : Measure (Z × Z)) : (m.map Prod.swap).map Prod.swap = m := by
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  rw [Measure.restrict_map measurable_swap (hA.prod (K.preserves.measurable hC)),
      show Prod.swap ⁻¹' (A ×ˢ (K.toFun ⁻¹' C)) = ((K.toFun ⁻¹' C) ×ˢ A)
        from Set.ext fun _ ↦ and_comm,
      hswap,← push_weight _ measurable_swap (hv.comp measurable_fst),
      Measure.map_map hf measurable_swap] at he
  have hm : ((r.restrict ((K.toFun ⁻¹' C) ×ˢ A)).map f).map Prod.swap =
      ((r.map f).withDensity (v ∘ Prod.snd)).map Prod.swap := by
    rw [Measure.map_map measurable_swap hf]
    exact he
  simpa only [hmap] using congrArg (fun m : Measure (Z × Z) ↦ m.map Prod.swap) hm

theorem IndependentFactors.project_test [StandardBorelSpace W] [StandardBorelSpace Z]
    (hi : IndependentFactors K (F.comp E))
    (hr : L.LimitCoupling p r) (hq : S.LimitCoupling p q)
    {C : Set W} (hC : MeasurableSet C)
    {u : X → ℝ≥0∞} (hu : Measurable u)
    (he : S.measure.withDensity u = (L.measure.restrict (K.toFun ⁻¹' C)).map E.toFun)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ v : Z → ℝ≥0∞, Measurable v ∧
      ((q.withDensity (u ∘ Prod.fst)).restrict (Prod.snd ⁻¹' A)).map
          (Prod.map F.toFun F.toFun) =
        (q.map (Prod.map F.toFun F.toFun)).withDensity (v ∘ Prod.snd) := by
  obtain ⟨v,hv,hm⟩ := hi.project_weight_snd K (F.comp E) hr (E.preserves.measurable hA) hC
  have hf := F.preserves.measurable.prodMap F.preserves.measurable
  have he' := E.preserves.measurable.prodMap E.preserves.measurable
  have hx : r.map (Prod.map (F.comp E).toFun (F.comp E).toFun) =
      q.map (Prod.map F.toFun F.toFun) := by
    rw [← (hr.factor E).unique hq,Measure.map_map hf he']
    rfl
  rw [hx] at hm
  refine ⟨v,hv,?_⟩
  rw [← hr.restrict_extension E hq (K.preserves.measurable hC) hu he hA,
    Measure.map_map hf he']
  exact hm

end Mixing
end
end

/-! ## LightMixing.Cluster -/

/-! # The simultaneous cluster point in Lemma 2.7 -/

section
noncomputable section
open MeasureTheory Set Filter LightMixing.Coupling
open scoped Topology ENNReal
namespace Mixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {S : System G X} {T : System G Y} {p : Ultrafilter G} {q : Measure (X × X)}

/-- The part of the replacement construction that is stable under averaging. -/
structure Replacement (q Q : Measure (X × X)) (F : X → Y) (ν : Measure Y) : Prop where
  fst : Q.fst = q.fst
  snd : Q.snd = q.snd
  zeros : ∀ A B, MeasurableSet A → MeasurableSet B → q (A ×ˢ B) = 0 → Q (A ×ˢ B) = 0
  balance : Balanced q Q F ν

theorem System.LimitCoupling.cluster (h : S.LimitCoupling p q) (F : FactorMap S T)
    (hl : T.IsLightlyMixingAlong p) :
    ∃ Q, Replacement q Q F.toFun T.measure := by
  obtain ⟨w,γ,hγ,ht⟩ := h.exists_weighted_sequence F hl
  obtain ⟨l,hl'⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hg₁ (n : ℕ) : (γ n).fst = S.measure := (hγ n).2.2.2.1
  have hg₂ (n : ℕ) : (γ n).snd = S.measure := (hγ n).2.2.2.2
  obtain ⟨Q,hf,hs,hQ⟩ := exists_rect_limit l γ hg₁ hg₂
  have he₁ : Q.fst = q.fst := hf.trans h.joining.fst.map_eq.symm
  refine ⟨Q,he₁,hs.trans h.joining.snd.map_eq.symm,?_,?_⟩
  · intro A B hA hB hz
    exact tendsto_nhds_unique (hQ A B hA hB) (tendsto_const_nhds.congr
      (fun n ↦ ((hγ n).2.2.1 hz).symm))
  have hm := F.preserves.measurable.prodMap F.preserves.measurable
  have he (n : ℕ) : (q.map (Prod.map F.toFun F.toFun)).withDensity (w n) =
      (γ n).map (Prod.map F.toFun F.toFun) := by
    rw [(hγ n).2.1, push_weight _ hm (hγ n).1]
  refine balanced_of_weights F.preserves.measurable he₁ (h.factor F).joining.snd.map_eq
    (fun n ↦ (hγ n).1) (fun n ↦ (hγ n).2.1) (fun n ↦ (hg₁ n).trans hf.symm) hQ ?_ ?_
  · intro n
    rw [he, Measure.snd, Measure.map_map measurable_snd hm]
    change (γ n).map (F.toFun ∘ Prod.snd) = _
    rw [← Measure.map_map F.preserves.measurable measurable_snd]
    change (γ n).snd.map F.toFun = _
    rw [hg₂, F.preserves.map_eq]
  · intro A B hA hB
    have hv := ht A B hA hB
    rw [← measureReal_prod_prod] at hv
    have hu := ENNReal.tendsto_ofReal (hv.mono_left hl')
    have hp (n : ℕ) : IsProbabilityMeasure (γ n) :=
      ⟨by rw [← Measure.fst_univ,hg₁,measure_univ]⟩
    simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
    simp_rw [he,Measure.map_apply hm (hA.prod hB)]
    exact hu

end Mixing
end
end

/-! ## LightMixing.Mean -/

/-! # Finite averages of admissible replacements -/

section
noncomputable section
open MeasureTheory Set Filter LightMixing.Coupling
open scoped Topology ENNReal
namespace Mixing
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {q : Measure (X × X)} {F : X → Y} {ν : Measure Y}

def meanCoupling (D : Finset I) (r : I → Measure (X × X)) : Measure (X × X) :=
  (D.card : ℝ≥0∞)⁻¹ • ∑ i ∈ D, r i

theorem meanCoupling_apply (D : Finset I) (r : I → Measure (X × X)) (A : Set (X × X)) :
    meanCoupling D r A = (D.card : ℝ≥0∞)⁻¹ * ∑ i ∈ D, r i A := by
  rw [meanCoupling,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]

private theorem mean_const {D : Finset I} (hD : D.Nonempty) (b : ℝ≥0∞) :
    (D.card : ℝ≥0∞)⁻¹ * ∑ _i ∈ D, b = b := by
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel _ (by finiteness),one_mul]
  exact_mod_cast hD.card_pos.ne'

private theorem column_test_sum (D : Finset I) (r : I → Measure (X × X))
    (A B : Set X) (u : X → ℝ≥0∞) :
    (∫⁻ x in B, u x ∂column (∑ i ∈ D, r i) A) =
      ∑ i ∈ D, ∫⁻ x in B, u x ∂column (r i) A := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [column]
  | @insert i D hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, column,Measure.restrict_add,
      Measure.map_add _ _ measurable_fst,Measure.restrict_add,lintegral_add_measure]
    rfl

theorem Replacement.mean {D : Finset I} (hD : D.Nonempty) {r : I → Measure (X × X)}
    (h : ∀ i, Replacement q (r i) F ν) : Replacement q (meanCoupling D r) F ν := by
  constructor
  · ext A hA
    rw [Measure.fst_apply hA, meanCoupling_apply]
    simp_rw [← Measure.fst_apply hA,fun i ↦ (h i).fst]
    exact mean_const hD _
  · ext A hA
    rw [Measure.snd_apply hA, meanCoupling_apply]
    simp_rw [← Measure.snd_apply hA,fun i ↦ (h i).snd]
    exact mean_const hD _
  · intro A B ha hb hz
    rw [meanCoupling_apply]
    simp_rw [fun i ↦ (h i).zeros _ _ ha hb hz]
    exact mean_const hD _
  · intro A u ha B hb
    have hc (c : ℝ≥0∞) (m : Measure (X × X)) :
        column (c • m) A = c • column m A := by
      rw [column,Measure.restrict_smul,Measure.map_smul _ measurable_fst.aemeasurable]
      rfl
    rw [meanCoupling,hc,Measure.restrict_smul,lintegral_smul_measure,
        smul_eq_mul,column_test_sum]
    simp_rw [fun i ↦ (h i).balance A u ha B hb]
    exact mean_const hD _

end Mixing
end
end

/-! ## LightMixing.Translate -/

/-! # Invariance of the replacement conditions under conjugation -/

section
noncomputable section
open MeasureTheory Filter Set LightMixing.Coupling
open scoped ENNReal Topology
namespace Mixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {q Q : Measure (X × X)}

theorem System.map_prodAct_inj (T : System G Y) (g : G) :
    Function.Injective (fun r : Measure (Y × Y) ↦ r.map (T.prodAct T g)) := by
  have hm (k : G) : Measurable (T.prodAct T k) :=
    (T.preserves k).measurable.prodMap (T.preserves k).measurable
  have he (r : Measure (Y × Y)) :
      (r.map (T.prodAct T g)).map (T.prodAct T g⁻¹) = r := by
    rw [Measure.map_map (hm g⁻¹) (hm g),← T.prodAct_mul,inv_mul_cancel,T.prodAct_one,
      Measure.map_id]
  intro r s h
  exact (he r).symm.trans ((congrArg (fun m : Measure (Y × Y) ↦ m.map (T.prodAct T g⁻¹)) h).trans (he s))

theorem FactorMap.map_prodAct (F : FactorMap S T) (g : G) (r : Measure (X × X)) :
    (r.map (Prod.map F.toFun F.toFun)).map (T.prodAct T g) =
      (r.map (S.prodAct S g)).map (Prod.map F.toFun F.toFun) := by
  have hf := F.preserves.measurable.prodMap F.preserves.measurable
  have hs : Measurable (S.prodAct S g) :=
    (S.preserves g).measurable.prodMap (S.preserves g).measurable
  have ht : Measurable (T.prodAct T g) :=
    (T.preserves g).measurable.prodMap (T.preserves g).measurable
  rw [Measure.map_map ht hf,Measure.map_map hf hs]
  congr 1
  funext x
  exact Prod.ext (congrFun (F.equivariant g).symm x.1) (congrFun (F.equivariant g).symm x.2)

theorem admissible_translate (hq : IsJoining S S q) (F : FactorMap S T)
    {A : Set X} {u : X → ℝ≥0∞} (ha : AdmissibleTest q F.toFun A u) (g : G) :
    AdmissibleTest q F.toFun (S.act g ⁻¹' A) (u ∘ S.act g) := by
  obtain ⟨hA,hu,hf,v,hv,he⟩ := ha
  have hs := (S.preserves g).measurable
  have ht := (T.preserves g).measurable
  have sm := (hq.invariant g).measurable
  have tm := ((hq.map F F).invariant g).measurable
  refine ⟨hs hA,hu.comp hs,?_,v ∘ T.act g,hv.comp ht,?_⟩
  · rw [show q.fst = S.measure from hq.fst.map_eq] at hf ⊢
    simp only [Function.comp_apply]
    rw [(S.preserves g).lintegral_comp hu]
    exact hf
  apply T.map_prodAct_inj g
  have he₁ : (q.withDensity ((u ∘ S.act g) ∘ Prod.fst)).map (S.prodAct S g) =
      q.withDensity (u ∘ Prod.fst) := by
    change (q.withDensity ((u ∘ Prod.fst) ∘ S.prodAct S g)).map _ = _
    rw [push_weight _ sm (hu.comp measurable_fst),(hq.invariant g).map_eq]
  have he₂ : ((q.map (Prod.map F.toFun F.toFun)).withDensity
      ((v ∘ T.act g) ∘ Prod.snd)).map (T.prodAct T g) =
      (q.map (Prod.map F.toFun F.toFun)).withDensity (v ∘ Prod.snd) := by
    change ((q.map _).withDensity ((v ∘ Prod.snd) ∘ T.prodAct T g)).map _ = _
    rw [push_weight _ tm (hv.comp measurable_snd),((hq.map F F).invariant g).map_eq]
  have hp : Prod.snd ⁻¹' (S.act g ⁻¹' A) = S.prodAct S g ⁻¹' (Prod.snd ⁻¹' A) := rfl
  dsimp only
  rw [he₂,F.map_prodAct,hp,← Measure.restrict_map sm (measurable_snd hA),he₁,he]

theorem Replacement.translate (hq : IsJoining S S q) (F : FactorMap S T)
    (h : Replacement q Q F.toFun T.measure) (g : G) :
    Replacement q (Q.map (S.prodAct S g)) F.toFun T.measure := by
  have hs := (S.preserves g).measurable
  have sm := (hq.invariant g).measurable
  refine ⟨?_,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst sm]
    change Q.map (S.act g ∘ Prod.fst) = _
    rw [← Measure.map_map hs measurable_fst]
    change Q.fst.map _ = _
    rw [h.fst,show q.fst = S.measure from hq.fst.map_eq, (S.preserves g).map_eq]
  · rw [Measure.snd,Measure.map_map measurable_snd sm]
    change Q.map (S.act g ∘ Prod.snd) = _
    rw [← Measure.map_map hs measurable_snd]
    change Q.snd.map _ = _
    rw [h.snd,show q.snd = S.measure from hq.snd.map_eq, (S.preserves g).map_eq]
  · intro A B ha hb hz
    rw [Measure.map_apply sm (ha.prod hb)]
    exact h.zeros _ _ (hs ha) (hs hb)
      (((hq.invariant g).measure_preimage (ha.prod hb).nullMeasurableSet).trans hz)
  · intro A u ha B hb
    have ht := h.balance _ _ (admissible_translate hq F ha g) _
      ((T.preserves g).measurable hb)
    have he : column q A = (column q (S.act g ⁻¹' A)).map (S.act g) := by
      have hcol := column_map q hs ha.1
      change column (q.map (S.prodAct S g)) A = _ at hcol
      rw [(hq.invariant g).map_eq] at hcol
      exact hcol
    change (∫⁻ x in F.toFun ⁻¹' B, u x ∂column (Q.map (Prod.map (S.act g) (S.act g))) A) = _
    rw [column_map Q hs ha.1, setLIntegral_map (F.preserves.measurable hb) ha.2.1 hs,
      ← preimage_comp,F.equivariant,preimage_comp,he,lintegral_map ha.2.1 hs]
    rw [(T.preserves g).measure_preimage hb.nullMeasurableSet] at ht
    exact ht

end Mixing
end
end

/-! ## LightMixing.Folner -/

/-! # Følner averaging with uniform control on events -/

section
noncomputable section
open Filter MeasureTheory Set Finset LightMixing
open scoped Topology ENNReal symmDiff Classical

namespace Mixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {q Q : Measure (X × X)}

omit [CommGroup G] in
theorem real_mean (D : Finset G) (r : G → Measure (X × X)) [∀ i, IsProbabilityMeasure (r i)]
    (A : Set (X × X)) :
    (meanCoupling D r).real A = (D.card : ℝ)⁻¹ * ∑ i ∈ D, (r i).real A := by
  simp only [Measure.real_def, meanCoupling_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]

omit [CommGroup G] in
private theorem sum_error (D E : Finset G) (u : G → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) :
    ∑ x ∈ D, u x ≤ (∑ x ∈ E, u x) + (D ∆ E).card := by
  have he : D ⊆ E ∪ (D ∆ E) := by
    intro x hx
    by_cases h : x ∈ E
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hx,h⟩))
  calc
    _ ≤ ∑ x ∈ E ∪ (D ∆ E), u x := sum_le_sum_of_subset_of_nonneg he (fun _ _ _ ↦ h0 _)
    _ ≤ (∑ x ∈ E, u x) + ∑ x ∈ D ∆ E, u x := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ h0 i))
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s := D ∆ E) (fun i _ ↦ h1 i)
      exact add_le_add le_rfl (by simpa using h)

def conjugateQ (S : System G X) (Q : Measure (X × X)) (g : G) : Measure (X × X) :=
  Q.map (S.prodAct S g)

theorem mean_defect (S : System G X) (Q : Measure (X × X)) [IsProbabilityMeasure Q]
    {D : Finset G} (hd : D.Nonempty) (g : G) {δ : ℝ}
    (hc : ((D ∆ D.image (fun x ↦ x * g)).card : ℝ) ≤ δ * D.card)
    {A : Set (X × X)} (ha : MeasurableSet A) :
    |(meanCoupling D (conjugateQ S Q)).real A -
      (meanCoupling D (conjugateQ S Q)).real (S.prodAct S g ⁻¹' A)| ≤ δ := by
  have hm (i : G) : Measurable (S.prodAct S i) :=
    (S.preserves i).measurable.prodMap (S.preserves i).measurable
  have hp (i : G) : IsProbabilityMeasure (conjugateQ S Q i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  let E := D.image (fun x ↦ x * g)
  let u (i : G) := (conjugateQ S Q i).real A
  have h0 (i : G) : 0 ≤ u i := measureReal_nonneg
  have h1 (i : G) : u i ≤ 1 := measureReal_le_one
  have he : (∑ i ∈ D, (conjugateQ S Q i).real (S.prodAct S g ⁻¹' A)) = ∑ i ∈ E, u i := by
    rw [show E = D.image (fun x ↦ x * g) from rfl, Finset.sum_image
      (mul_left_injective g).injOn]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u,conjugateQ,Measure.real_def,Measure.map_apply (hm _) ((hm g) ha),
      Measure.map_apply (hm _) ha,← preimage_comp,← S.prodAct_mul,mul_comm g i]
  rw [real_mean,real_mean,he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ)⁻¹)]
  have hd' : (0 : ℝ) < D.card := by exact_mod_cast hd.card_pos
  rw [inv_mul_le_iff₀ hd',mul_comm (D.card : ℝ)]
  apply le_trans _ hc
  apply abs_sub_le_iff.mpr
  have h := sum_error D E u h0 h1
  have h' := sum_error E D u h0 h1
  rw [symmDiff_comm E D] at h'
  change (∑ i ∈ D, u i) - (∑ i ∈ E, u i) ≤ ((D ∆ E).card : ℝ) ∧
      (∑ i ∈ E, u i) - (∑ i ∈ D, u i) ≤ ((D ∆ E).card : ℝ)
  constructor <;> linarith

end Mixing
end
end

/-! ## LightMixing.Equivariant -/

/-! # Equivariant replacement by averaging over the acting group -/

section
noncomputable section
open Filter MeasureTheory Set LightMixing LightMixing.Coupling
open scoped Topology ENNReal symmDiff Classical
namespace Mixing
variable {G X Y I : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {q Q : Measure (X × X)}

theorem Replacement.limit {l : Ultrafilter I} {r : I → Measure (X × X)}
    {F : X → Y} (hm : Measurable F) {ν : Measure Y} (hr : ∀ i, Replacement q (r i) F ν)
    (hf : Q.fst = q.fst) (hs : Q.snd = q.snd)
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i ↦ r i (A ×ˢ B)) (l : Filter I) (𝓝 (Q (A ×ˢ B)))) :
    Replacement q Q F ν := by
  refine ⟨hf,hs,?_,?_⟩
  · intro A B hA hB hz
    exact tendsto_nhds_unique (ht _ _ hA hB)
      (tendsto_const_nhds.congr (fun i ↦ ((hr i).zeros A B hA hB hz).symm))
  · intro A u ha B hb
    have h₁ (i : I) := (hr i).fst.trans hf.symm
    exact tendsto_nhds_unique (test_restrict h₁ ht ha.1 (hm hb) ha.2.1
      (by rw [hf]; exact ha.2.2.1))
      (tendsto_const_nhds.congr (fun i ↦ ((hr i).balance A u ha B hb).symm))

private theorem equal_limit {l : Ultrafilter I} {a b : I → ℝ} {x y : ℝ}
    (ha : Tendsto a (l : Filter I) (𝓝 x)) (hb : Tendsto b (l : Filter I) (𝓝 y))
    {δ : I → ℝ} (hδ : Tendsto δ (l : Filter I) (𝓝 0))
    (he : ∀ᶠ i in (l : Filter I), |a i - b i| ≤ δ i) : x = y :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto (ha.sub hb).abs hδ he))

theorem Replacement.equivariant [Countable G] [StandardBorelSpace X]
    (hq : IsJoining S S q) (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure) :
    ∃ Q' : Measure (X × X), IsJoining S S Q' ∧ Replacement q Q' F.toFun T.measure := by
  have hqf : q.fst = S.measure := hq.fst.map_eq
  have hqs : q.snd = S.measure := hq.snd.map_eq
  have : IsProbabilityMeasure Q := ⟨by rw [← Measure.fst_univ,h.fst,hqf,measure_univ]⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat G
  let δ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  choose D hd he using fun n ↦ abelian_folner_window ((Finset.range n).image s)
    (show 0 < δ n by unfold δ; positivity)
  let r (n : ℕ) := meanCoupling (D n) (conjugateQ S Q)
  have hr (n : ℕ) : Replacement q (r n) F.toFun T.measure :=
    Replacement.mean (hd n) (fun g ↦ h.translate hq F g)
  obtain ⟨l,hl⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨Q',hf,hs',ht⟩ := exists_rect_limit l r (μ := S.measure) (ν := S.measure)
    (fun n ↦ (hr n).fst.trans hqf) (fun n ↦ (hr n).snd.trans hqs)
  have hp : IsProbabilityMeasure Q' := ⟨by rw [← Measure.fst_univ,hf,measure_univ]⟩
  refine ⟨Q',⟨hp,⟨measurable_fst,hf⟩,⟨measurable_snd,hs'⟩,?_⟩,
    Replacement.limit F.preserves.measurable hr (hf.trans hqf.symm) (hs'.trans hqs.symm) ht⟩
  intro g
  have hg := (hq.invariant g).measurable
  refine ⟨hg,?_⟩
  apply Measure.ext_prod
  intro A B ha hb
  rw [Measure.map_apply hg (ha.prod hb)]
  have hlim (C D : Set X) (hc : MeasurableSet C) (hd : MeasurableSet D) :
      Tendsto (fun n ↦ (r n).real (C ×ˢ D)) (l : Filter ℕ) (𝓝 (Q'.real (C ×ˢ D))) :=
    (ENNReal.tendsto_toReal (measure_ne_top Q' _)).comp (ht C D hc hd)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfin : Q'.real (A ×ˢ B) = Q'.real (S.prodAct S g ⁻¹' (A ×ˢ B)) := by
    refine equal_limit (hlim A B ha hb)
      (hlim _ _ ((S.preserves g).measurable ha) ((S.preserves g).measurable hb))
      (hδ.mono_left hl) ?_
    obtain ⟨k,hk⟩ := hs g
    filter_upwards [hl (eventually_gt_atTop k)] with n hn
    exact mean_defect S Q (hd n) g
      (he n g (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hn,hk⟩)) (ha.prod hb)
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal hfin.symm

end Mixing
end
end

/-! ## LightMixing.Replacement -/

/-! # Lemma 2.7 in the coupling formulation

The indicator identity is tested over arbitrary invariant extensions V.
In particular, a joining with W is obtained by taking V to be the joining
system and using its two coordinate factor maps. No new choice of Q is made
when changing the extension. -/

section
noncomputable section
open Filter MeasureTheory Set LightMixing.Coupling
open scoped ENNReal Topology
namespace Mixing
variable {G V X W Z : Type*} [CommGroup G] [MeasurableSpace V] [MeasurableSpace X]
  [MeasurableSpace W] [MeasurableSpace Z] {L : System G V} {S : System G X}
  {R : System G W} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}

theorem Replacement.intertwine [StandardBorelSpace V] [StandardBorelSpace W]
    [StandardBorelSpace Z] (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q)
    (E : FactorMap L S) (K : FactorMap L R) (hi : IndependentFactors K (F.comp E))
    {C : Set W} (hC : MeasurableSet C)
    {u : X → ℝ≥0∞} (hu : Measurable u)
    (he : S.measure.withDensity u = (L.measure.restrict (K.toFun ⁻¹' C)).map E.toFun)
    {A : Set X} (hA : MeasurableSet A) {B : Set Z} (hB : MeasurableSet B) :
    (∫⁻ x in F.toFun ⁻¹' B, u x ∂column Q A) = T.measure B * ∫⁻ x, u x ∂column q A := by
  obtain ⟨r,hr⟩ := L.exists_limitCoupling p
  have hu' : (∫⁻ x, u x ∂q.fst) ≠ ⊤ := by
    rw [show q.fst = S.measure from hq.joining.fst.map_eq,
        ← Measure.restrict_univ (μ := S.measure), ← withDensity_apply _ MeasurableSet.univ,he]
    exact measure_ne_top _ _
  exact h.balance A u ⟨hA,hu,hu',hi.project_test E K F hr hq hC hu he hA⟩ B hB

end Mixing

namespace LightMixing
open Mixing

/-- Lemma 2.7. The self-joining is the bistochastic kernel representation
of a Markov operator commuting with the group. The universal testing property
is given by Replacement.intertwine. -/
theorem lemma2_7 {G X Z : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Z]
    {S : Mixing.System G X} {T : Mixing.System G Z}
    (F : FactorMap S T) (p : Ultrafilter G) (hl : T.IsLightlyMixingAlong p) :
    ∃ q Q, S.LimitCoupling p q ∧ IsJoining S S Q ∧ Replacement q Q F.toFun T.measure := by
  obtain ⟨q,hq⟩ := S.exists_limitCoupling p
  obtain ⟨r,hr⟩ := hq.cluster F hl
  obtain ⟨Q,hQ,h⟩ := hr.equivariant hq.joining F
  exact ⟨q,Q,hq,hQ,h⟩

end LightMixing
end
end
