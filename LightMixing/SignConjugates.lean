module

public import LightMixing.MildExample
public import LightMixing.ReplacementJoining
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mixing.FMZDisintegration
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.DegreeColor -/

/-! # Finite colorings of finite orbit windows -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  [CountablySeparated X] {T : Mixing.System G X}

omit [CountablySeparated X] in
/-- Measure of a sequence of events whose indicators vanish eventually. -/
theorem vanishing_bad_events {μ : Measure X} [IsFiniteMeasure μ] {B : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (B n)) (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ B n) :
    Tendsto (fun n ↦ μ.real (B n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n ↦ ∫ x, (B n).indicator (1 : X → ℝ) x ∂μ)
      atTop (𝓝 (∫ _x : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) _
      (integrable_const _)
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ B n <;> simp [hx]
    · filter_upwards [h] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [hn]
    · intro n
      exact (measurable_const.indicator (hm n)).aestronglyMeasurable
  simpa only [integral_indicator_one (hm _), integral_zero] using hi

/-- A finite partition separates all translates in a prescribed finite window
outside an arbitrarily small measurable set. -/
theorem finite_orbit_coloring
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (F : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (c : X → Fin m) (C : Set X), Measurable c ∧ MeasurableSet C ∧
      T.measure.real C < ε ∧ ∀ x ∉ C, InjOn (fun g ↦ c (T.act g x)) (F : Set G) := by
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let u := fun (n : ℕ) (x : X) (j : Fin n) ↦ f x j.val
  have hu (n : ℕ) : Measurable (u n) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp hf
  let B := fun n : ℕ ↦ {x | ¬ ∀ a b : F, u n (T.act a x) = u n (T.act b x) → a = b}
  have hm (n : ℕ) : MeasurableSet (B n) := by
    change MeasurableSet {x | ∀ a b : F, u n (T.act a x) = u n (T.act b x) → a = b}ᶜ
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases hab : a = b
    · simp [hab]
    · simpa [hab,Set.compl_ofPred] using (measurableSet_eq_fun
        ((hu n).comp (T.preserves a).measurable) ((hu n).comp (T.preserves b).measurable)).compl
  have hv : ∀ᵐ x ∂T.measure, ∀ᶠ n in atTop, x ∉ B n := by
    filter_upwards [hfree] with x hx
    simp only [B,mem_ofPred_eq,not_not]
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ ↦ hab
    have hd : T.act a x ≠ T.act b x := by
      intro h
      have hne : b.val⁻¹ * a.val ≠ 1 :=
        fun he' ↦ hab (Subtype.ext (inv_mul_eq_one.mp he').symm)
      apply hx _ hne
      rw [T.act_mul, Function.comp_apply, h]
      change (T.act b.val⁻¹ ∘ T.act b) x = x
      rw [← T.act_mul,inv_mul_cancel,T.act_one]
      rfl
    have hd' : ∃ k, f (T.act a x) k ≠ f (T.act b x) k := by
      by_contra! h
      exact hd (hi (funext h))
    obtain ⟨k,hk⟩ := hd'
    filter_upwards [eventually_gt_atTop k] with n hn
    intro e
    exact (hk (congrFun e ⟨k,hn⟩)).elim
  obtain ⟨n,hn⟩ := ((vanishing_bad_events hm hv).eventually_lt_const he).exists
  let e := Fintype.equivFin (Fin n → Bool)
  refine ⟨_,e ∘ u n,B n,(measurable_of_countable _).comp (hu n),hm n,hn,?_⟩
  intro x hx a ha b hb he'
  exact congrArg Subtype.val ((not_not.mp hx) ⟨a,ha⟩ ⟨b,hb⟩ (e.injective he'))

end LightMixing
end

/-! ## LightMixing.DegreeFineColor -/

/-! # A fine partition with uniformly small cells on a free action -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {T : Mixing.System G X}

/-- Distinct labels on many translates force every cell to have small mass. -/
theorem orbit_cell_bound {F : Finset G} (hF : F.Nonempty)
    {m : ℕ} {c : X → Fin m} (hc : Measurable c) {C : Set X} (hC : MeasurableSet C)
    (hsep : ∀ x ∉ C, InjOn (fun g ↦ c (T.act g x)) (F : Set G)) (i : Fin m) :
    T.measure.real (c ⁻¹' {i}) ≤ 1 / (F.card : ℝ) + T.measure.real C := by
  let B := c ⁻¹' {i}
  have hB : MeasurableSet B := hc (measurableSet_singleton _)
  let D : F → Set X := fun g ↦ T.act g ⁻¹' B \ C
  have hD (g : F) : MeasurableSet (D g) := ((T.preserves g).measurable hB).diff hC
  have hd : Pairwise (fun g h ↦ Disjoint (D g) (D h)) := by
    intro g h hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (Subtype.ext (hsep x hx.2 g.property h.property
      ((show c (T.act g x) = i from hx.1).trans (show c (T.act h x) = i from hy.1).symm)))
  have hle (g : F) : T.measure.real B - T.measure.real C ≤ T.measure.real (D g) := by
    rw [sub_le_iff_le_add, ← (T.preserves g).measureReal_preimage hB.nullMeasurableSet]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have hh : ∑ _g : F, (T.measure.real B - T.measure.real C) ≤ 1 := by
    apply (Finset.sum_le_sum fun g _ ↦ hle g).trans
    rw [← measureReal_iUnion_fintype hd hD]
    simp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hh
  rw [← sub_le_iff_le_add, le_div_iff₀ (show 0 < (F.card : ℝ) by
    exact_mod_cast Finset.card_pos.mpr hF), mul_comm]
  exact hh

/-- Include a large auxiliary window to obtain a partition that is both
separating on the prescribed orbit segment and uniformly fine. -/
theorem fine_orbit_coloring [Infinite G] [CountablySeparated X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (F : Finset G) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∃ (m : ℕ) (c : X → Fin m) (C : Set X), Measurable c ∧ MeasurableSet C ∧
      T.measure.real C < ε ∧ (∀ i, T.measure.real (c ⁻¹' {i}) ≤ η) ∧
      ∀ x ∉ C, InjOn (fun g ↦ c (T.act g x)) (F : Set G) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < η / 2 by positivity)
  obtain ⟨M,hM⟩ := Finset.exists_card_eq (α := G) (n+1)
  obtain ⟨m,c,C,hc,hC,hsmall,hsep⟩ := finite_orbit_coloring hfree (F ∪ M)
    (lt_min he (show 0 < η / 2 by positivity))
  obtain ⟨he',hη'⟩ := lt_min_iff.mp hsmall
  refine ⟨m,c,C,hc,hC,he',?_,fun x hx ↦ (hsep x hx).mono Finset.subset_union_left⟩
  intro i
  have hm : M.Nonempty := Finset.card_pos.mp (by rw [hM]; omega)
  have hb := orbit_cell_bound (T := T) hm hc hC
    (fun x hx ↦ (hsep x hx).mono Finset.subset_union_right) i
  rw [hM,Nat.cast_add,Nat.cast_one] at hb
  linarith

end LightMixing
end

/-! ## LightMixing.DegreeVariance -/

/-! # Choosing signs simultaneously for finitely many correlation tests -/

section

open MeasureTheory Filter Set
open scoped BigOperators Classical

namespace LightMixing

variable {X L J Ω : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Integrating only over the overlap of the two label pairs gives a bound
uniform in the second labelling. -/
theorem label_covariance_bound {u v : X → L} (hu : Measurable u)
    {δ : ℝ} (hs : ∀ i, μ.real (u ⁻¹' {i}) ≤ δ)
    (D : Ω → X → ℝ) (hi : ∀ s, Integrable (D s) μ) (hb : ∀ s x, |D s x| ≤ 1)
    (hcov : ∀ x y, u y ≠ u x → u y ≠ v x → (𝔼 s, D s x * D s y) = 0) :
    (𝔼 s, (∫ x, D s x ∂μ) ^ 2) ≤ 2 * δ := by
  have houter (s : Ω) : Integrable (fun x ↦ D s x * ∫ y, D s y ∂μ) μ :=
    (hi s).mul_const _
  have hb' (x : X) : (𝔼 s, D s x * ∫ y, D s y ∂μ) ≤ 2 * δ := by
    let E := u ⁻¹' {u x} ∪ u ⁻¹' {v x}
    have he : MeasurableSet E :=
      (hu (measurableSet_singleton _)).union (hu (measurableSet_singleton _))
    have hm : μ.real E ≤ 2 * δ :=
      (measureReal_union_le _ _).trans (by rw [two_mul]; exact add_le_add (hs _) (hs _))
    have hc (s : Ω) : Integrable (fun y ↦ D s x * D s y) μ := (hi s).const_mul _
    simp_rw [← integral_const_mul]
    rw [← int_finite_average (fun s y ↦ D s x * D s y) hc]
    refine le_trans ?_ hm
    rw [← integral_indicator_one he]
    apply integral_mono (integrable_finite_average _ hc) ((integrable_const _).indicator he)
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      apply Finset.expect_le Finset.univ_nonempty
      intro s _
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (hb _ _)
    · rw [indicator_of_notMem hy]
      exact (hcov x y (fun h ↦ hy (Or.inl h)) (fun h ↦ hy (Or.inr h))).le
  calc
    _ = ∫ x, 𝔼 s, D s x * (∫ y, D s y ∂μ) ∂μ := by
      rw [int_finite_average (fun s x ↦ D s x * ∫ y, D s y ∂μ) houter]
      simp only [integral_mul_const,sq]
    _ ≤ ∫ _x, (2 * δ) ∂μ := integral_mono (integrable_finite_average _ houter)
      (integrable_const _) hb'
    _ = 2 * δ := by simp

variable [Fintype L]

/-- A single assignment realizes a small centered error on every test. -/
theorem choose_correlation_signs [Fintype J] {u v : X → L}
    (hu : Measurable u) (hv : Measurable v)
    {δ ε : ℝ} (he : 0 < ε) (hδ : Fintype.card J * (2 * δ) < ε ^ 2)
    (hs : ∀ i, μ.real (u ⁻¹' {i}) ≤ δ)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, |f j x| ≤ 1) :
    ∃ s : L → Bool, ∀ j, |∫ x, f j x * signError s (u x) (v x) ∂μ| < ε := by
  let D := fun (j : J) (s : L → Bool) (x : X) ↦ f j x * signError s (u x) (v x)
  have h (j : J) : (𝔼 s, (∫ x, D j s x ∂μ) ^ 2) ≤ 2 * δ := by
    apply label_covariance_bound (v := v) hu hs (D j)
      (signError_integrable hu hv (hf j) (hb j))
    · intro s x
      dsimp only [D]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (signError_abs _ _ _)
    · intro x y h₁ h₂
      exact signError_cov_zero h₁ h₂ _ _
  have hs' : (𝔼 s, ∑ j, (∫ x, D j s x ∂μ) ^ 2) < ε ^ 2 := by
    rw [Finset.expect_sum_comm]
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ ↦ h j))
    simpa using hδ
  obtain ⟨s,_,hsum⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty hs'
  refine ⟨s, fun j ↦ ?_⟩
  have hlt := lt_of_le_of_lt (Finset.single_le_sum
    (f := fun j ↦ (∫ x, D j s x ∂μ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) hsum
  change |∫ x, D j s x ∂μ| < ε
  exact (sq_lt_sq.mp hlt).trans_eq (abs_of_pos he)

end LightMixing
end

/-! ## LightMixing.DegreeSelection -/

/-! # A deterministic sign selection for every finite list of bounded tests -/

section

open MeasureTheory Filter Set Equiv
open scoped BigOperators Classical symmDiff

namespace LightMixing

variable {X L J : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Perturbing the equality event costs at most its symmetric difference. -/
theorem signed_test_perturbation {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(∫ x in A, f x ∂μ) - ∫ x in B, f x ∂μ| ≤ μ.real (A ∆ B) := by
  have hi : Integrable f μ := bounded_sign_integrable hf hb
  have hm := hA.symmDiff hB
  rw [← integral_indicator hA, ← integral_indicator hB,
    ← integral_sub (hi.indicator hA) (hi.indicator hB), ← Real.norm_eq_abs,
    ← integral_indicator_one hm]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono ((hi.indicator hA).sub (hi.indicator hB)).norm
    ((integrable_const _).indicator hm) ?_
  intro x
  change ‖A.indicator f x - B.indicator f x‖ ≤ (A ∆ B).indicator 1 x
  by_cases ha : x ∈ A <;> by_cases hb' : x ∈ B <;>
    simp [ha,hb',Set.mem_symmDiff,Real.norm_eq_abs,hb]

namespace LabelWindow

def comp (A : LabelWindow X L) {R : X → X} (hR : Measurable R) : LabelWindow X L where
  labels := A.labels ∘ R
  nonempty := fun x ↦ A.nonempty (R x)
  measurable := fun i ↦ hR (A.measurable i)

variable [LinearOrder L] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- A single choice works on all tests. The sign depends only on the label
window, hence is automatically unchanged wherever the anchor is unchanged. -/
theorem choose_window_sign [Fintype J] (A : LabelWindow X L) {R : X → X}
    (hR : Measurable R) {E C : Set X} (hE : MeasurableSet E) (hC : MeasurableSet C)
    {δ η ε : ℝ} (hδ : 0 ≤ δ) (he : 0 < ε) (hη : Fintype.card J * (2 * η) < ε ^ 2)
    (h : ∀ x ∉ C, A.GoodPair (A.comp hR) E δ x)
    (hs : ∀ i, μ.real {x | i ∈ A.labels x} ≤ η)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, |f j x| ≤ 1) :
    ∃ σ : X → ℝ, Measurable σ ∧ (∀ x, |σ x| = 1) ∧
      (∀ x y, A.labels x = A.labels y → σ x = σ y) ∧
      ∀ j, |(∫ x, f j x * (σ x * σ (R x)) ∂μ) - ∫ x in E, f j x ∂μ| <
        ε + (δ + μ.real C) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    (expected_mistakes (μ := μ) A (A.comp hR) hE hC hδ h)
  let u := A.pick p
  let v := (A.comp hR).pick p
  have hu : Measurable u := A.measurable_pick p
  have hv : Measurable v := (A.comp hR).measurable_pick p
  have ht (i : L) : μ.real (u ⁻¹' {i}) ≤ η := by
    refine (measureReal_mono ?_).trans (hs i)
    intro x hx
    rw [show i = A.pick p x from (show u x = i from hx).symm]
    exact priorityWinner_mem _ _ _
  obtain ⟨s,hsign⟩ := choose_correlation_signs hu hv he hη ht f hf hb
  let σ := labelSign s ∘ u
  have hσ : Measurable σ := (measurable_of_countable _).comp hu
  have hσb (x : X) : |σ x| = 1 := labelSign_abs s _
  refine ⟨σ,hσ,hσb,?_,?_⟩
  · intro x y hxy
    have hxy' : A.pick p x = A.pick p y := by
      unfold pick
      congr
    exact congrArg (labelSign s) hxy'
  intro j
  let B := {x | u x = v x}
  have hB : MeasurableSet B := measurableSet_eq_fun hu hv
  have hfi : Integrable (f j) μ := bounded_sign_integrable (hf j) (hb j)
  have hi : Integrable (fun x ↦ f j x * (σ x * σ (R x))) μ := by
    apply bounded_sign_integrable ((hf j).mul (hσ.mul (hσ.comp hR)))
    intro x
    simpa only [Function.comp_apply,Pi.mul_apply,abs_mul,hσb,mul_one] using hb j x
  have hmain : |(∫ x, f j x * (σ x * σ (R x)) ∂μ) - ∫ x in B, f j x ∂μ| < ε := by
    rw [← integral_indicator hB, ← integral_sub hi (hfi.indicator hB)]
    refine lt_of_eq_of_lt (congrArg abs (integral_congr_ae ?_)) (hsign j)
    apply Eventually.of_forall
    intro x
    change f j x * (labelSign s (u x) * labelSign s (v x)) - B.indicator (f j) x =
      f j x * signError s (u x) (v x)
    by_cases hu' : u x = v x <;> simp [B,signError,hu']
  have hpert := (signed_test_perturbation (μ := μ) (hf j) (hb j) hB hE).trans hp
  exact (abs_sub_le _ (∫ x in B, f j x ∂μ) _).trans_lt
    (add_lt_add_of_lt_of_le hmain hpert)

end LabelWindow

end LightMixing
end

/-! ## LightMixing.DegreeSites -/

/-! # Label windows of translated points -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G X L : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Taking images can only reduce the size of the symmetric difference. -/
theorem image_boundary_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a b : Finset α) (f : α → β) :
    (a.image f ∆ b.image f).card ≤ (a ∆ b).card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := a ∆ b) (f := f))
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rcases hx with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i,Finset.mem_symmDiff.mpr
      (Or.inl ⟨hi,fun e ↦ hb (Finset.mem_image_of_mem _ e)⟩),rfl⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨i,Finset.mem_symmDiff.mpr
      (Or.inr ⟨hi,fun e ↦ ha (Finset.mem_image_of_mem _ e)⟩),rfl⟩

/-- Pointwise images of a fixed window under measurable functions. -/
def labeledSites {I : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]
    [DecidableEq L] (F : Finset I) (hF : F.Nonempty) (c : I → X → L)
    (hc : ∀ g, Measurable (c g)) : LabelWindow X L where
  labels := fun x ↦ F.image fun i ↦ c i x
  nonempty := fun _ ↦ hF.image _
  measurable := by
    intro i
    have he : {x | i ∈ F.image fun j ↦ c j x} = ⋃ j : F, (c j) ⁻¹' {i} := by
      ext x
      simp
    rw [he]
    exact MeasurableSet.iUnion fun j ↦ hc _ (measurableSet_singleton _)

variable {m : ℕ}

/-- A color picked from the orbit window has a measurable representative in the window.
The tie-breaking rule is fixed even on the exceptional set. -/
theorem representative_of_pick (F : Finset G) (hF : F.Nonempty)
    (c : X → Fin m) (hc : Measurable c)
    (p : Equiv.Perm (Fin m)) :
    let A := labeledSites F hF (fun g ↦ c ∘ T.act g)
      (fun g ↦ hc.comp (T.preserves g).measurable)
    ∃ s : X → F, (∀ i, MeasurableSet (s ⁻¹' {i})) ∧
      Measurable (fun x ↦ T.act (s x) x) ∧
      ∀ x, c (T.act (s x) x) = A.pick p x := by
  intro A
  obtain ⟨g,hg⟩ := hF
  let r : ((F → Fin m) × Fin m) → F := fun w ↦
    if h : ∃ j, w.1 j = w.2 then h.choose else ⟨g,hg⟩
  let W : X → ((F → Fin m) × Fin m) := fun x ↦
    (fun j ↦ c (T.act j x), A.pick p x)
  have hm : Measurable W :=
    (Measurable.of_eval fun j : F ↦ hc.comp (T.preserves j).measurable).prodMk
      (A.measurable_pick p)
  let s := r ∘ W
  have hs (i : F) : MeasurableSet (s ⁻¹' {i}) := hm (Set.to_countable (r ⁻¹' {i})).measurableSet
  refine ⟨s,hs,?_,?_⟩
  · intro B hB
    have he : (fun x ↦ T.act (s x) x) ⁻¹' B =
        ⋃ i : F, s ⁻¹' {i} ∩ T.act i ⁻¹' B := by
      ext x
      simp
    rw [he]
    exact MeasurableSet.iUnion fun i ↦ (hs i).inter ((T.preserves i).measurable hB)
  · intro x
    have hmem : A.pick p x ∈ F.image fun j ↦ c (T.act j x) := priorityWinner_mem _ _ _
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hmem
    have h : ∃ j, (W x).1 j = (W x).2 := ⟨⟨i,hi⟩,he⟩
    change (W x).1 (r (W x)) = (W x).2
    rw [show r (W x) = h.choose by simp only [r,dite_eq_left h]]
    exact h.choose_spec

end LightMixing
end

/-! ## LightMixing.DegreeAnchor -/

/-! # The nearly invariant choice of an anchor, Lemma 4.3 -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [CountablySeparated X]
    {T : Mixing.System G X}

/-- On an essentially free action of an abelian group, a measurable choice
of a site in a fixed finite orbit window changes with probability below
the given tolerance under each of a prescribed finite set of translates. -/
theorem exists_almost_invariant_anchor
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (E : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Finset G) (s : X → F), F.Nonempty ∧ (∀ i, MeasurableSet (s ⁻¹' {i})) ∧
      Measurable (fun x ↦ T.act (s x) x) ∧
      ∀ g ∈ E, T.measure.real {x | T.act (s (T.act g x)) (T.act g x) ≠ T.act (s x) x} < ε := by
  let δ := ε / (2 * (E.card + 1 : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hbound : δ + (E.card : ℝ) * (δ + δ) < ε := by
    have hid : δ * (2 * (E.card + 1 : ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨F,hF,hfol⟩ := abelian_folner_window E hδ
  let U := fun g : G ↦ F.image fun a ↦ a * g
  let K := F ∪ E.biUnion U
  obtain ⟨m,c,C,hc,hC,hsmall,hsep⟩ := finite_orbit_coloring hfree K hδ
  let A := labeledSites F hF (fun g ↦ c ∘ T.act g)
    (fun g ↦ hc.comp (T.preserves g).measurable)
  let B := fun g : G ↦ A.comp (T.preserves g).measurable
  have heq (g : G) (x : X) : (B g).labels x =
      (U g).image fun a ↦ c (T.act a x) := by
    unfold U
    rw [Finset.image_image]
    simp only [B,LabelWindow.comp,A,labeledSites,Function.comp_def,T.act_mul]
  have hg (g : E) (x : X) (hx : x ∉ C) : A.GoodPair (B g) univ δ x := by
    refine ⟨fun _ ↦ ?_,fun hn ↦ (hn (mem_univ _)).elim⟩
    have hcard : (A.labels x).card = F.card :=
      Finset.card_image_iff.mpr ((hsep x hx).mono Finset.subset_union_left)
    have hu : F.card ≤ (A.labels x ∪ (B g).labels x).card :=
      hcard.ge.trans (Finset.card_le_card Finset.subset_union_left)
    have hp : 0 < ((A.labels x ∪ (B g).labels x).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr hF).trans_le hu
    apply (div_le_iff₀ hp).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast hu :
      (F.card : ℝ) ≤ (A.labels x ∪ (B g).labels x).card) hδ.le)
    rw [heq]
    refine le_trans ?_ (hfol _ g.property)
    exact_mod_cast image_boundary_le F (U g) (fun a ↦ c (T.act a x))
  obtain ⟨p,hp⟩ := LabelWindow.choose_priorities (μ := T.measure) (fun _ : E ↦ A)
    (fun g ↦ B g) (fun _ ↦ univ) (fun _ ↦ C)
    (fun _ ↦ MeasurableSet.univ) (fun _ ↦ hC) (fun _ ↦ δ) (fun _ ↦ hδ.le) hg
  obtain ⟨s,hs,hb,hpick⟩ := representative_of_pick (T := T) F hF c hc p
  refine ⟨F,s,hF,hs,hb,?_⟩
  intro g hge
  let D := A.mistakes (B g) univ p
  have hd : T.measure.real D ≤ E.card * (δ + δ) := by
    have h := hp ⟨g,hge⟩
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall.le) (by positivity))
  have hs' : {x | T.act (s (T.act g x)) (T.act g x) ≠ T.act (s x) x} ⊆ C ∪ D := by
    intro x hne
    by_cases hx : x ∈ C
    · exact Or.inl hx
    right
    apply Set.mem_symmDiff.mpr
    refine Or.inr ⟨mem_univ _,?_⟩
    intro h
    change A.pick p x = A.pick p (T.act g x) at h
    have hu : (s (T.act g x)).val * g ∈ U g :=
      Finset.mem_image.mpr ⟨_,(s (T.act g x)).property,rfl⟩
    have hk : (s (T.act g x)).val * g ∈ K :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hge,hu⟩)
    have he : c (T.act ((s (T.act g x)).val * g) x) = c (T.act (s x) x) := by
      rw [T.act_mul, Function.comp_apply, hpick, hpick]
      exact h.symm
    have he' := hsep x hx hk (Finset.mem_union_left _ (s x).property) he
    apply hne
    change (T.act (s (T.act g x)) ∘ T.act g) x = T.act (s x) x
    rw [← T.act_mul, he']
  exact (measureReal_mono hs').trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_le_add hsmall.le hd).trans_lt hbound))

end LightMixing
end

/-! ## LightMixing.DegreeAvoidance -/

/-! # Difference sequences with simultaneous power avoidance

The difference ultrafilter itself avoids every forbidden value. This gives the
diagonal choice in the support cover construction without preliminary thinning.
-/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal symmDiff

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

/-- No fixed nonidentity element can occur frequently as a fixed power along
the difference ultrafilter, even in the presence of torsion. -/
theorem power_avoidance (p : Ultrafilter G) (m : ℤ) {g : G} (hg : g ≠ 1) :
    ∀ᶠ b in ((p * inverseUltrafilter p : Ultrafilter G) : Filter G), b ^ m ≠ g := by
  rw [Ultrafilter.eventually_mul]
  by_cases h : ∃ c : G, ∀ᶠ b in (p : Filter G), b ^ m = c
  · obtain ⟨c,hc⟩ := h
    filter_upwards [hc] with b hb
    rw [inverseUltrafilter, Ultrafilter.coe_map, eventually_map]
    filter_upwards [hc] with a ha
    rw [mul_zpow, inv_zpow, ha, hb, mul_inv_cancel]
    exact hg.symm
  · apply Eventually.of_forall
    intro b
    rw [inverseUltrafilter, Ultrafilter.coe_map, eventually_map]
    have he : ∀ᶠ a in (p : Filter G), ¬ a ^ m = g⁻¹ * b ^ m :=
      Ultrafilter.eventually_not.mpr (fun he ↦ h ⟨_,he⟩)
    filter_upwards [he] with a ha
    intro hab
    rw [mul_zpow, inv_zpow] at hab
    exact ha (by rw [← hab, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one])

private theorem rectangle_approx (g : G) {A B C D : Set X}
    (hB : MeasurableSet B) (hD : MeasurableSet D) :
    T.measure.real (C ∩ T.act g ⁻¹' D) ≤
      T.measure.real (A ∩ T.act g ⁻¹' B) + (T.measure.real (A ∆ C) + T.measure.real (B ∆ D)) := by
  have hsub : C ∩ T.act g ⁻¹' D ⊆ (A ∩ T.act g ⁻¹' B) ∪
      ((A ∆ C) ∪ T.act g ⁻¹' (B ∆ D)) := by
    intro x hx
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_symmDiff] at hx ⊢
    tauto
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  refine (measureReal_union_le _ _).trans ?_
  rw [(T.preserves g).measureReal_preimage (hB.symmDiff hD).nullMeasurableSet]

variable [Countable G] [StandardBorelSpace X]

/-- Extract an escaping sequence retaining all rectangle coefficients and
all countably many power avoidance conditions. -/
theorem escaping_avoidance_sequence {q : Ultrafilter G} (hq : q ∈ freeUltrafilters G)
    (hav : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ b in (q : Filter G), b ^ m ≠ g)
    (c : Set X → Set X → ℝ)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' B)) (q : Filter G) (𝓝 (c A B))) :
    ∃ t : ℕ → G, Tendsto t atTop cofinite ∧
      (∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ n in atTop, t n ^ m ≠ g) ∧
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ T.measure.real (A ∩ T.act (t n) ⁻¹' B)) atTop (𝓝 (c A B)) := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat G
  let _ : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  let r : Set X → Set X → G → ℝ := fun A B g ↦ T.measure.real (A ∩ T.act g ⁻¹' B)
  let L₁ : Filter G := ⨅ m : ℤ, ⨅ g : {g : G // g ≠ 1}, 𝓟 {b : G | b ^ m ≠ g.val}
  let L₂ : Filter G := ⨅ A : 𝒜, ⨅ B : 𝒜, comap (r A B) (𝓝 (c A B))
  let L : Filter G := cofinite ⊓ L₁ ⊓ L₂
  have h₁ : (q : Filter G) ≤ L₁ := le_iInf fun m ↦ le_iInf fun g ↦
    le_principal_iff.mpr (hav m g.val g.property)
  have h₂ : (q : Filter G) ≤ L₂ := le_iInf fun A ↦ le_iInf fun B ↦
    (h _ _ (hd.measurable _ A.property) (hd.measurable _ B.property)).le_comap
  let _ : NeBot L := neBot_of_le (le_inf (le_inf hq h₁) h₂)
  obtain ⟨t,ht⟩ := Filter.exists_seq_tendsto L
  refine ⟨t, ht.mono_right (inf_le_left.trans inf_le_left), ?_, ?_⟩
  · intro m g hg
    have hle : L ≤ 𝓟 {b : G | b ^ m ≠ g} :=
      inf_le_left.trans (inf_le_right.trans
        ((iInf_le _ m).trans (iInf_le _ (⟨g,hg⟩ : {g : G // g ≠ 1}))))
    exact (ht.mono_right hle).eventually (mem_principal.mpr Subset.rfl)
  · have hdens (A B : 𝒜) : Tendsto (r A B ∘ t) atTop (𝓝 (c A B)) :=
      tendsto_comap.comp (ht.mono_right
        (inf_le_right.trans ((iInf_le _ A).trans (iInf_le _ B))))
    intro A B hA hB
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hap (E : Set X) (hm : MeasurableSet E) :
        ∃ C : 𝒜, T.measure.real (E ∆ C.val) < ε / 6 := by
      obtain ⟨C,hC,hδ⟩ := hd.approx E hm (measure_ne_top _ _) (ε / 6) (by positivity)
      refine ⟨⟨C,hC⟩, ?_⟩
      have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hδ
      rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 6)] at hh
    obtain ⟨C,hC⟩ := hap _ hA
    obtain ⟨D,hD⟩ := hap _ hB
    have hnear (g : G) : dist (r A B g) (r C D g) ≤ ε / 3 := by
      have hu := rectangle_approx (T := T) (A := A) (C := C.val) g hB
        (hd.measurable _ D.property)
      have hv := rectangle_approx (T := T) (A := C.val) (C := A) g
        (hd.measurable _ D.property) hB
      rw [symmDiff_comm C.val, symmDiff_comm D.val] at hv
      rw [Real.dist_eq, abs_le]
      dsimp only [r]
      constructor <;> linarith
    have hnear' : dist (c C D) (c A B) ≤ ε / 3 := by
      rw [dist_comm]
      exact le_of_tendsto ((h A B hA hB).dist (h C D (hd.measurable _ C.property)
        (hd.measurable _ D.property))) (Eventually.of_forall hnear)
    filter_upwards [Metric.tendsto_nhds.mp (hdens C D) (ε / 3) (by positivity)] with n hn
    change dist (r A B (t n)) (c A B) < ε
    change dist (r C D (t n)) (c C D) < ε / 3 at hn
    refine lt_of_le_of_lt (dist_triangle4 _ (r C D (t n)) (c C D) _) ?_
    linarith [hnear (t n)]

/-- The weak limit of differences can be realized along a sequence satisfying (4.2). -/
theorem FiniteRectangleLimit.difference_sequence [Fintype ι] {p : Ultrafilter G}
    {w : ι → ℝ} {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hp : p ∈ freeUltrafilters G)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∃ t : ℕ → G, Tendsto t atTop cofinite ∧
      (∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ n in atTop, t n ^ m ≠ g) ∧
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ T.measure.real (A ∩ T.act (t n) ⁻¹' B)) atTop
          (𝓝 (∑ i, w i * ∑ j, w j * T.measure.real (S i ⁻¹' A ∩ S j ⁻¹' B))) := by
  have hp' : inverseUltrafilter p ∈ freeUltrafilters G := by
    change ((inverseUltrafilter p : Ultrafilter G) : Filter G) ≤ cofinite
    rw [inverseUltrafilter, Ultrafilter.coe_map]
    exact (inv_injective.tendsto_cofinite).mono_left hp
  exact escaping_avoidance_sequence (mul_mem_freeUltrafilters hp')
    (fun m _ hg ↦ power_avoidance p m hg) _ (fun _ _ hA hB ↦ h.difference hS hA hB)

end LightMixing
end

/-! ## LightMixing.DegreeSlide -/

/-! # Sliding windows on an orbit with possible torsion -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G L : Type*} [CommGroup G] [DecidableEq L]

/-- A one-place slide can remove or introduce only the two endpoint labels. -/
theorem slide_endpoints (u : ℕ → L) (n : ℕ) :
    (Finset.range n).image u ∆ (Finset.range n).image (fun j ↦ u (j+1)) ⊆ {u 0,u n} := by
  intro z hz
  rcases Finset.mem_symmDiff.mp hz with ⟨h,h'⟩|⟨h,h'⟩
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    cases j with
    | zero => simp
    | succ j =>
      exact (h' (Finset.mem_image.mpr
        ⟨j,Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hj)),rfl⟩)).elim
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hj
    by_cases he : j+1 = n
    · simp [he]
    exact (h' (Finset.mem_image.mpr ⟨j+1, Finset.mem_range.mpr (by omega),rfl⟩)).elim

/-- If the orbit wraps around, the two windows coincide. Otherwise the first
window has full cardinality and the boundary consists of at most two points. -/
theorem slide_boundary (u : ℕ → L) (n : ℕ) (hn : 0 < n)
    (a : G) (hu : ∀ i ≤ n, ∀ j ≤ n, u i = u j ↔ a ^ i = a ^ j) :
    let A := (Finset.range n).image u
    let B := (Finset.range n).image (fun j ↦ u (j+1))
    ((A ∆ B).card : ℝ) / (A ∪ B).card ≤ 2 / (n : ℝ) := by
  intro A B
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hend : A ∆ B ⊆ {u 0,u n} := slide_endpoints _ _
  by_cases hd : ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ a ^ d = 1
  · obtain ⟨d,hd,hdn,hpow⟩ := hd
    have h₀ : u 0 ∈ A ∧ u 0 ∈ B := by
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn),
        Finset.mem_image.mpr ⟨d-1,Finset.mem_range.mpr (by omega),?_⟩⟩
      rw [Nat.sub_add_cancel hd, hu d hdn 0 (by omega),hpow,pow_zero]
    have h₁ : u n ∈ A ∧ u n ∈ B := by
      refine ⟨Finset.mem_image.mpr ⟨n-d,Finset.mem_range.mpr (by omega),?_⟩,
        Finset.mem_image.mpr ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩⟩
      · rw [hu _ (by omega) _ (by omega)]
        calc
          _ = a ^ (n-d) * a ^ d := by rw [hpow,mul_one]
          _ = _ := by rw [← pow_add,Nat.sub_add_cancel hdn]
      · rw [Nat.sub_add_cancel hn]
    have he : A ∆ B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have h := hend hz
      rw [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · rw [Finset.mem_symmDiff] at hz
        tauto
      · rw [Finset.mem_symmDiff] at hz
        tauto
    rw [he,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity
  · have hinj : InjOn u (Finset.range n : Set ℕ) := by
      intro i hi j hj e
      have hi' := (Finset.mem_range.mp hi).le
      have hj' := (Finset.mem_range.mp hj).le
      have hpow := (hu i hi' j hj').mp e
      have aux (r s : ℕ) (hs : s ≤ n) (hrs : r < s) (he : a ^ r = a ^ s) : False := by
        apply hd
        refine ⟨s-r,by omega,by omega,?_⟩
        apply mul_left_cancel (a := a ^ r)
        rw [← pow_add,Nat.add_sub_of_le hrs.le,mul_one,he]
      rcases lt_trichotomy i j with h|h|h
      · exact (aux _ _ hj' h hpow).elim
      · exact h
      · exact (aux _ _ hi' h hpow.symm).elim
    have ha : A.card = n := (Finset.card_image_iff.mpr hinj).trans (Finset.card_range _)
    have h₁ : n ≤ (A ∪ B).card := ha.ge.trans (Finset.card_le_card Finset.subset_union_left)
    have h₂ : (A ∆ B).card ≤ 2 := by
      refine (Finset.card_le_card hend).trans ?_
      by_cases hh : u 0 = u n <;> simp [hh]
    exact div_le_div₀ (by norm_num) (by exact_mod_cast h₂) hpos (by exact_mod_cast h₁)

end LightMixing
end

/-! ## LightMixing.DegreeTags -/

/-! # Separating the finite windows that carry the signs -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G X D : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

def avoidsWindow (F : Finset G) (n : ℕ) (a : G) : Prop :=
  ∀ i < n, ∀ j < n, ∀ r s : F, a ^ i * r.val = a ^ (j+1) * s.val → r = s

/-- Only finitely many of the power avoidance conditions are needed. -/
theorem eventually_avoidsWindow {t : ℕ → G}
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g)
    (F : Finset G) (n : ℕ) :
    ∀ᶠ k in atTop, avoidsWindow F n (t k) := by
  have h (i j : Fin n) (r s : F) : ∀ᶠ k in atTop,
      t k ^ i.val * r.val = t k ^ (j.val+1) * s.val → r = s := by
    by_cases hrs : r = s
    · exact Eventually.of_forall fun _ _ ↦ hrs
    have hn : s.val * r.val⁻¹ ≠ 1 :=
      fun e ↦ hrs (Subtype.ext (mul_inv_eq_one.mp e).symm)
    filter_upwards [ht ((i.val : ℤ) - ((j.val+1 : ℕ) : ℤ)) _ hn] with k hk
    intro e
    apply (hk _).elim
    rw [zpow_sub,zpow_natCast,zpow_natCast]
    calc
      _ = (t k ^ i.val * r.val) * ((t k ^ (j.val+1))⁻¹ * r.val⁻¹) := by
        rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
      _ = _ := by rw [e, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  have h' : ∀ᶠ k in atTop, ∀ i j : Fin n, ∀ r s : F,
      t k ^ i.val * r.val = t k ^ (j.val+1) * s.val → r = s :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_all.mpr fun r ↦ eventually_all.mpr fun s ↦ h i j r s
  filter_upwards [h'] with k hk i hi j hj
  exact hk ⟨i,hi⟩ ⟨j,hj⟩

def signSites (F : Finset G) (n : ℕ) (a : G) : Finset G :=
  (Finset.range (n+1)).biUnion fun i ↦ F.image (fun r ↦ a ^ i * r)

theorem mem_signSites {F : Finset G} {n i : ℕ} (a : G) (hi : i ≤ n)
    (r : F) : a ^ i * r.val ∈ signSites F n a :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
    Finset.mem_image_of_mem _ r.property⟩

variable [Fintype D] {m : ℕ} {F : Finset G}

def signTag (b : X → X) (d : X → D) (c : X → Fin m) (a : G)
    (T : Mixing.System G X) (i : ℕ) (x : X) :=
  Fintype.equivFin (D × Fin m) (d (b x), c (T.act (a ^ i) (b x)))

/-- The label pair is encoded as one finite integer, so no ordering on
the partition cells is required. -/
theorem signTag_eq_iff (b : X → X) (d : X → D) (c : X → Fin m)
    (a : G) (i j : ℕ) (x y : X) :
    signTag b d c a T i x = signTag b d c a T j y ↔
      d (b x) = d (b y) ∧ c (T.act (a ^ i) (b x)) = c (T.act (a ^ j) (b y)) := by
  rw [signTag,signTag,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

def typeEvent (s : X → F) (b : X → X) (d : X → D) (R : X → X) : Set X :=
  {x | s x = s (R x) ∧ d (b x) = d (b (R x))}

/-- The two windows either slide by one step or are disjoint. -/
theorem signTag_good_pair (s : X → F) (b : X → X) (hb : ∀ x, b x = T.act (s x) x)
    (d : X → D) (c : X → Fin m) {a : G} {n : ℕ} (hn : 0 < n)
    (ha : avoidsWindow F n a) (A : LabelWindow X (Fin (Fintype.card (D × Fin m))))
    (hA : ∀ x, A.labels x = (Finset.range n).image (fun i ↦ signTag b d c a T i x))
    (x : X) (hx : InjOn (fun g ↦ c (T.act g x)) (signSites F n a : Set G)) :
    A.GoodPair (A.comp (T.preserves a).measurable)
      (typeEvent s b d (T.act a)) (2 / (n : ℝ)) x := by
  let u := fun i ↦ signTag b d c a T i x
  let v := fun i ↦ signTag b d c a T i (T.act a x)
  have h₁ (i : ℕ) : T.act (a ^ i) (b x) = T.act (a ^ i * (s x).val) x := by
    rw [hb,T.act_mul,Function.comp_apply]
  have h₂ (i : ℕ) : T.act (a ^ i) (b (T.act a x)) =
      T.act (a ^ (i+1) * (s (T.act a x)).val) x := by
    rw [hb,pow_succ,mul_assoc,mul_comm a (s (T.act a x)).val,T.act_mul,
      T.act_mul _ a, Function.comp_apply,Function.comp_apply]
  have h' (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) :
      u i = u j ↔ a ^ i = a ^ j := by
    unfold u
    rw [signTag_eq_iff, and_iff_right rfl,h₁,h₁]
    exact ⟨fun e ↦ mul_right_cancel (hx (mem_signSites a hi _) (mem_signSites a hj _) e),
      fun e ↦ by rw [e]⟩
  constructor
  · intro he
    have hshift (i : ℕ) : v i = u (i+1) := by
      unfold u v
      rw [signTag_eq_iff,h₁,h₂,← he.1]
      exact ⟨he.2.symm,rfl⟩
    change ((A.labels x ∆ A.labels (T.act a x)).card : ℝ) /
      (A.labels x ∪ A.labels (T.act a x)).card ≤ _
    rw [hA,hA]
    have heq : v = fun i ↦ u (i+1) := funext hshift
    change (((Finset.range n).image u ∆ (Finset.range n).image v).card : ℝ) /
      ((Finset.range n).image u ∪ (Finset.range n).image v).card ≤ _
    rw [heq]
    exact slide_boundary u n hn a h'
  · intro he
    change Disjoint (A.labels x) (A.labels (T.act a x))
    rw [hA,hA]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hz'
    obtain ⟨hd,hc⟩ := (signTag_eq_iff _ _ _ _ _ _ _ _).mp e.symm
    rw [h₁,h₂] at hc
    rw [Finset.mem_range] at hi hj
    exact he ⟨ha i hi j hj _ _
      (hx (mem_signSites a hi.le _) (mem_signSites a hj _) hc),hd⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeAnchoredSign -/

/-! # Signs on the chosen anchors -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G X D J : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    [Fintype D] {F : Finset G} {m : ℕ}

/-- The mass of the set of starts at which a label occurs is bounded by
the number of possible sites times the largest cell measure. -/
theorem signTag_mass_bound (s : X → F) (b : X → X) (hb : ∀ x, b x = T.act (s x) x)
    (d : X → D) {c : X → Fin m} (hc : Measurable c)
    {κ : ℝ} (hsmall : ∀ i, T.measure.real (c ⁻¹' {i}) ≤ κ)
    (a : G) (n : ℕ) (i : Fin (Fintype.card (D × Fin m))) :
    T.measure.real {x | i ∈ (Finset.range n).image (fun j ↦ signTag b d c a T j x)} ≤
      (signSites F n a).card * κ := by
  let l := ((Fintype.equivFin (D × Fin m)).symm i).2
  let Z (g : G) := T.act g ⁻¹' (c ⁻¹' {l})
  have hz (g : G) : T.measure.real (Z g) ≤ κ := by
    unfold Z
    rw [(T.preserves g).measureReal_preimage (hc (measurableSet_singleton _)).nullMeasurableSet]
    exact hsmall _
  have hsub : {x | i ∈ (Finset.range n).image (fun j ↦ signTag b d c a T j x)} ⊆
      ⋃ g ∈ signSites F n a, Z g := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
    refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨mem_signSites a (Finset.mem_range.mp hj).le (s x),?_⟩⟩
    change c (T.act (a ^ j * (s x).val) x) = l
    unfold l
    rw [← he,signTag,Equiv.symm_apply_apply,T.act_mul,Function.comp_apply,hb]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h := Finset.sum_le_sum (s := signSites F n a) (fun g _ ↦ hz g)
  simpa using h

variable [MeasurableSpace D] [MeasurableSingletonClass D]

omit [CommGroup G] in
theorem measurable_typeEvent {s : X → F} (hs : ∀ i, MeasurableSet (s ⁻¹' {i}))
    {b : X → X} (hb : Measurable b) {d : X → D} (hd : Measurable d)
    {R : X → X} (hR : Measurable R) : MeasurableSet (typeEvent s b d R) := by
  have he : typeEvent s b d R = (⋃ i : F, s ⁻¹' {i} ∩ R ⁻¹' (s ⁻¹' {i})) ∩
      {x | d (b x) = d (b (R x))} := by
    ext x
    simp [typeEvent,eq_comm]
  rw [he]
  exact (MeasurableSet.iUnion fun i ↦ (hs i).inter (hR (hs i))).inter
    (measurableSet_eq_fun (hd.comp hb) ((hd.comp hb).comp hR))

/-- Quantitative form of the second sign selection. The sign is a function
of the anchor and the same choice works for every test. -/
theorem exists_anchored_sign [Infinite G] [CountablySeparated X] [Fintype J]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    {s : X → F} (hs : ∀ i, MeasurableSet (s ⁻¹' {i}))
    {b : X → X} (hb : Measurable b) (hbs : ∀ x, b x = T.act (s x) x)
    {d : X → D} (hd : Measurable d)
    {n : ℕ} (hn : 0 < n) {a : G} (ha : avoidsWindow F n a)
    {ε : ℝ} (he : 0 < ε) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hbf : ∀ j x, |f j x| ≤ 1) :
    ∃ σ : X → ℝ, Measurable σ ∧ (∀ x, |σ x| = 1) ∧
      (∀ x y, b x = b y → σ x = σ y) ∧
      ∀ j, |(∫ x, f j x * (σ x * σ (T.act a x)) ∂T.measure) -
        ∫ x in typeEvent s b d (T.act a), f j x ∂T.measure| < 2 * ε + 2 / (n : ℝ) := by
  let η := ε ^ 2 / (2 * (Fintype.card J + 1 : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hj : Fintype.card J * (2 * η) < ε ^ 2 := by
    have he' : η * (2 * (Fintype.card J + 1 : ℝ)) = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  let K := signSites F n a
  let κ := η / (K.card + 1 : ℝ)
  have hκ : 0 < κ := by unfold κ; positivity
  have hk : K.card * κ ≤ η := by
    have hk' : κ * (K.card + 1 : ℝ) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨m,c,C,hc,hC,hbad,hsmall,hsep⟩ := fine_orbit_coloring hfree K he hκ
  have htm (i : ℕ) : Measurable (signTag b d c a T i) :=
    (measurable_of_countable _).comp ((hd.comp hb).prodMk
      (hc.comp ((T.preserves (a ^ i)).measurable.comp hb)))
  let A := labeledSites (Finset.range n) (by exact ⟨0, Finset.mem_range.mpr hn⟩)
    (signTag b d c a T) htm
  have hmass (i : Fin (Fintype.card (D × Fin m))) :
      T.measure.real {x | i ∈ A.labels x} ≤ η :=
    (signTag_mass_bound s b hbs d hc hsmall a n i).trans hk
  have hR := (T.preserves a).measurable
  have hg (x : X) (hx : x ∉ C) : A.GoodPair (A.comp hR) (typeEvent s b d (T.act a))
      (2 / (n : ℝ)) x := signTag_good_pair s b hbs d c hn ha A (fun _ ↦ rfl) x (hsep x hx)
  obtain ⟨σ,hσ,habs,hconst,hest⟩ := A.choose_window_sign hR
    (measurable_typeEvent hs hb hd hR) hC (by positivity) he hj hg hmass f hf hbf
  refine ⟨σ,hσ,habs,?_,fun j ↦ ?_⟩
  · intro x y hxy
    apply hconst
    simp [A,labeledSites,signTag,hxy]
  · linarith [hest j]

end LightMixing
end

/-! ## LightMixing.DegreeGraph -/

/-! # Diagonal approximation and rectangle tests on finite partitions -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X I : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} [IsFiniteMeasure q] {t : ℕ → G}

/-- Weak convergence of graphs, expressed using the coefficients of indicators. -/
def GraphRectangleLimit (T : Mixing.System G X) (t : ℕ → G) (q : Measure (X × X)) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun k ↦ T.measure.real (A ∩ T.act (t k) ⁻¹' B)) atTop
      (𝓝 (q.real (A ×ˢ B)))

variable [Fintype I]

/-- Matrix coefficient convergence with the equality-of-types event inserted. -/
theorem GraphRectangleLimit.type_tests (h : GraphRectangleLimit T t q)
    (u : X → I) (hu : ∀ i, MeasurableSet (u ⁻¹' {i}))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun k ↦ T.measure.real
        ((A ∩ T.act (t k) ⁻¹' B) ∩ {x | u x = u (T.act (t k) x)})) atTop
      (𝓝 (q.real ((A ×ˢ B) ∩ {w | u w.1 = u w.2}))) := by
  let P := fun i ↦ A ∩ u ⁻¹' {i}
  let Q := fun i ↦ B ∩ u ⁻¹' {i}
  have hp (i : I) : MeasurableSet (P i) := hA.inter (hu i)
  have hq (i : I) : MeasurableSet (Q i) := hB.inter (hu i)
  have he (g : G) : T.measure.real ((A ∩ T.act g ⁻¹' B) ∩ {x | u x = u (T.act g x)}) =
      ∑ i, T.measure.real (P i ∩ T.act g ⁻¹' Q i) := by
    have he' : ((A ∩ T.act g ⁻¹' B) ∩ {x | u x = u (T.act g x)}) =
        ⋃ i, P i ∩ T.act g ⁻¹' Q i := by
      ext x
      constructor
      · rintro ⟨⟨ha,hb⟩,e⟩
        exact mem_iUnion.mpr ⟨u x,⟨ha,rfl⟩,hb,(show u x = u (T.act g x) from e).symm⟩
      · intro hx
        obtain ⟨i,⟨ha,he⟩,hb,he'⟩ := mem_iUnion.mp hx
        exact ⟨⟨ha,hb⟩,(show u x = i from he).trans (show u (T.act g x) = i from he').symm⟩
    rw [he']
    apply measureReal_iUnion_fintype _ (fun i ↦ (hp i).inter ((T.preserves g).measurable (hq i)))
    intro i j hne
    exact Set.disjoint_left.mpr fun x hx hy ↦
      hne ((show u x = i from hx.1.2).symm.trans hy.1.2)
  have he' : ((A ×ˢ B) ∩ {w | u w.1 = u w.2}) = ⋃ i, P i ×ˢ Q i := by
    ext w
    constructor
    · rintro ⟨⟨ha,hb⟩,e⟩
      exact mem_iUnion.mpr ⟨u w.1,⟨ha,rfl⟩,hb,(show u w.1 = u w.2 from e).symm⟩
    · intro hw
      obtain ⟨i,⟨ha,he⟩,hb,he'⟩ := mem_iUnion.mp hw
      exact ⟨⟨ha,hb⟩,(show u w.1 = i from he).trans (show u w.2 = i from he').symm⟩
  have hd : Pairwise (fun i j ↦ Disjoint (P i ×ˢ Q i) (P j ×ˢ Q j)) :=
    fun i j hne ↦ Set.disjoint_left.mpr fun w hw hw' ↦
      hne ((show u w.1 = i from hw.1.2).symm.trans hw'.1.2)
  simp_rw [he,he', measureReal_iUnion_fintype (μ := q) hd (fun i ↦ (hp i).prod (hq i)) (fun i ↦ measure_ne_top _ _)]
  exact tendsto_finsetSum _ (fun i _ ↦ h _ _ (hp i) (hq i))

variable [CountablySeparated X] [MeasurableEq X]

/-- The anchor and translate index determine the source. A finite prefix of
the anchor code therefore suffices to approximate the diagonal under the
limiting coupling, even if the diagonal has positive mass. -/
theorem anchor_separating_prefix (q : Measure (X × X)) [IsFiniteMeasure q]
    {s : X → I} (hs : ∀ i, MeasurableSet (s ⁻¹' {i}))
    {b : X → X} (hb : Measurable b)
    (hi : ∀ x y, s x = s y → b x = b y → x = y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (d : X → Fin n → Bool), Measurable d ∧
      q.real {w | (s w.1,d (b w.1)) = (s w.2,d (b w.2)) ∧ w.1 ≠ w.2} < ε := by
  obtain ⟨f,hf,hfi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let d := fun (n : ℕ) (x : X) (i : Fin n) ↦ f x i.val
  have hd (n : ℕ) : Measurable (d n) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp hf
  let C := fun n : ℕ ↦ {w : X × X |
    (s w.1,d n (b w.1)) = (s w.2,d n (b w.2)) ∧ w.1 ≠ w.2}
  have hm (n : ℕ) : MeasurableSet (C n) := by
    have heq : {w : X × X | s w.1 = s w.2} = ⋃ i, (s ⁻¹' {i}) ×ˢ (s ⁻¹' {i}) := by
      ext w
      simp [eq_comm]
    have hm' : MeasurableSet {w : X × X | s w.1 = s w.2} := by
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦ (hs i).prod (hs i)
    simp only [C, Prod.mk.injEq]
    exact (hm'.inter (measurableSet_eq_fun ((hd n).comp (hb.comp measurable_fst))
      ((hd n).comp (hb.comp measurable_snd)))).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hv : ∀ᵐ w ∂q, ∀ᶠ n in atTop, w ∉ C n := by
    apply Eventually.of_forall
    intro w
    by_cases hb' : b w.1 = b w.2
    · apply Eventually.of_forall
      rintro n ⟨he,hne⟩
      exact hne (hi _ _ (congrArg Prod.fst he) hb')
    obtain ⟨i,hi'⟩ : ∃ i, f (b w.1) i ≠ f (b w.2) i := by
      by_contra! h
      exact hb' (hfi (funext h))
    filter_upwards [eventually_gt_atTop i] with n hn h
    exact hi' (congrFun (congrArg Prod.snd h.1) ⟨i,hn⟩)
  obtain ⟨n,hn⟩ := ((vanishing_bad_events hm hv).eventually_lt_const he).exists
  exact ⟨n,d n,hd n,hn⟩

end LightMixing
end

/-! ## LightMixing.DegreeFiniteSign -/

/-! # The finite approximation in the sign lemma -/

section

noncomputable section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X J : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} [IsFiniteMeasure q] {t : ℕ → G}

/-- The signed matrix coefficient between two indicators. -/
def signedRectangle (T : Mixing.System G X) (a : G) (σ : X → ℝ) (A B : Set X) : ℝ :=
  ∫ x in A ∩ T.act a ⁻¹' B, σ x * σ (T.act a x) ∂T.measure

def diagonalRectangle (q : Measure (X × X)) (A B : Set X) : ℝ :=
  q.real ((A ×ˢ B) ∩ {w | w.1 = w.2})

theorem diagonalRectangle_error {I : Type*} (u : X → I) (A B : Set X) :
    |q.real ((A ×ˢ B) ∩ {w | u w.1 = u w.2}) - diagonalRectangle q A B| ≤
      q.real {w | u w.1 = u w.2 ∧ w.1 ≠ w.2} := by
  have hsub : ((A ×ˢ B) ∩ {w | w.1 = w.2}) ⊆ ((A ×ˢ B) ∩ {w | u w.1 = u w.2}) :=
    fun _ hw ↦ ⟨hw.1,congrArg u hw.2⟩
  unfold diagonalRectangle
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)), sub_le_iff_le_add]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro w hw
  by_cases he : w.1 = w.2
  · exact Or.inr ⟨hw.1,he⟩
  · exact Or.inl ⟨hw.2,he⟩

theorem sign_translation_bound [MeasurableEq X] {b : X → X} (hb : Measurable b)
    {σ : X → ℝ} (hs : ∀ x, |σ x| = 1) (hconst : ∀ x y, b x = b y → σ x = σ y)
    (g : G) : (∫ x, (σ (T.act g x) - σ x) ^ 2 ∂T.measure) ≤
      4 * T.measure.real {x | b (T.act g x) ≠ b x} := by
  let C := {x | b (T.act g x) ≠ b x}
  have hm : MeasurableSet C := (measurableSet_eq_fun
    (hb.comp (T.preserves g).measurable) hb).compl
  have hle (x : X) : (σ (T.act g x) - σ x) ^ 2 ≤ C.indicator (fun _ ↦ (4 : ℝ)) x := by
    by_cases he : b (T.act g x) = b x
    · simp [C,he,hconst _ _ he]
    · rw [indicator_of_mem (show x ∈ C from he)]
      have h₀ := abs_sub (σ (T.act g x)) (σ x)
      rw [hs,hs] at h₀
      nlinarith [sq_abs (σ (T.act g x) - σ x),abs_nonneg (σ (T.act g x) - σ x)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((integrable_const _).indicator hm) (Eventually.of_forall hle)).trans ?_
  rw [integral_indicator hm, setIntegral_const,smul_eq_mul,mul_comm]

theorem signedRectangle_of_indicator {a : G} {σ : X → ℝ} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x, (A ∩ T.act a ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x *
      (σ x * σ (T.act a x)) ∂T.measure) = signedRectangle T a σ A B := by
  have h (x : X) := Set.indicator_mul_left (i := x) (A ∩ T.act a ⁻¹' B)
    (fun _ ↦ (1 : ℝ)) (fun x ↦ σ x * σ (T.act a x))
  simp_rw [← h, one_mul, integral_indicator (hA.inter ((T.preserves a).measurable hB))]
  rfl

variable [CountablySeparated X] [MeasurableEq X] [Infinite G]

/-- Finite-test version of Lemma 4.3, with arbitrary finite families of
translations and measurable rectangles and an arbitrary prescribed tail. -/
theorem finite_sign_selection [Fintype J]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g)
    (E : Finset G) (A B : J → Set X) (hA : ∀ j, MeasurableSet (A j))
    (hB : ∀ j, MeasurableSet (B j)) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ k ≥ N, ∃ σ : X → ℝ, Measurable σ ∧ (∀ x, |σ x| = 1) ∧
      (∀ g ∈ E, (∫ x, (σ (T.act g x) - σ x) ^ 2 ∂T.measure) < ε) ∧
      ∀ j, |signedRectangle T (t k) σ (A j) (B j) - diagonalRectangle q (A j) (B j)| < ε := by
  let δ := ε / 10
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨F,s,_,hs,hb,hshift⟩ := exists_almost_invariant_anchor hfree E hδ
  let b := fun x ↦ T.act (s x) x
  have hi (x y : X) (heq : s x = s y) (h : b x = b y) : x = y := by
    unfold b at h
    rw [heq] at h
    have hinj : Function.LeftInverse (T.act (s y).val⁻¹) (T.act (s y)) := by
      intro z
      change (T.act (s y).val⁻¹ ∘ T.act (s y)) z = z
      rw [← T.act_mul,inv_mul_cancel,T.act_one]
      rfl
    exact hinj.injective h
  obtain ⟨r,d,hd,hsmall⟩ := anchor_separating_prefix q hs hb hi hδ
  let u := fun x ↦ (s x,d (b x))
  have hu (i : F × (Fin r → Bool)) : MeasurableSet (u ⁻¹' {i}) := by
    have heq : u ⁻¹' {i} = s ⁻¹' {i.1} ∩ (d ∘ b) ⁻¹' {i.2} := by
      ext x
      simp [u, Prod.ext_iff]
    rw [heq]
    exact (hs i.1).inter ((hd.comp hb) (measurableSet_singleton i.2))
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / δ)
  have hn' : 0 < (n : ℝ) := (show 0 < 2 / δ by positivity).trans hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hnδ : 2 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  have htests := eventually_all.mpr (fun j : J ↦
    Metric.tendsto_nhds.mp (hlim.type_tests u hu (hA j) (hB j)) δ hδ)
  obtain ⟨k,hN,ha,hclose⟩ := ((eventually_ge_atTop N).and
    ((eventually_avoidsWindow ht F n).and htests)).exists
  let f := fun j : J ↦ (A j ∩ T.act (t k) ⁻¹' B j).indicator (fun _ ↦ (1 : ℝ))
  have hm (j : J) := (hA j).inter ((T.preserves (t k)).measurable (hB j))
  have hf (j : J) : Measurable (f j) := measurable_const.indicator (hm j)
  have hbf (j : J) (x : X) : |f j x| ≤ 1 := by
    by_cases hx : x ∈ A j ∩ T.act (t k) ⁻¹' B j <;> simp [f,hx]
  obtain ⟨σ,hσ,habs,heq,hest⟩ := exists_anchored_sign hfree hs hb
    (fun x ↦ rfl) hd hn0 ha hδ f hf hbf
  refine ⟨k,hN,σ,hσ,habs,?_,?_⟩
  · intro g hg
    apply lt_of_le_of_lt (sign_translation_bound hb habs heq g)
    have h := hshift g hg
    unfold δ at h
    linarith
  · intro j
    have hevent : typeEvent s b d (T.act (t k)) = {x | u x = u (T.act (t k) x)} := by
      ext x
      simp [typeEvent,u]
    have hsign := hest j
    unfold f at hsign
    rw [signedRectangle_of_indicator (hA j) (hB j), setIntegral_indicator (hm j),
      setIntegral_const,smul_eq_mul,mul_one,inter_comm,hevent] at hsign
    have hc := hclose j
    rw [Real.dist_eq] at hc
    have hdg := (diagonalRectangle_error (q := q) u (A j) (B j)).trans_lt hsmall
    have h₁ := abs_lt.mp hsign
    have h₂ := abs_lt.mp hc
    have h₃ := abs_lt.mp hdg
    have hd' : 10 * δ = ε := by unfold δ; ring
    exact abs_lt.mpr (by constructor <;> linarith)

end LightMixing
end
end

/-! ## LightMixing.DegreeSignDense -/

/-! # Extending sign estimates from a dense collection of events -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical symmDiff

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} [IsFiniteMeasure q] {t : ℕ → G}

theorem GraphRectangleLimit.diagonal_approx (h : GraphRectangleLimit T t q)
    {A B C D : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    |diagonalRectangle q A B - diagonalRectangle q C D| ≤
      T.measure.real (A ∆ C) + T.measure.real (B ∆ D) := by
  have he : q.real ((A ∆ C) ×ˢ univ) = T.measure.real (A ∆ C) := by
    have hu := h _ _ (hA.symmDiff hC) MeasurableSet.univ
    simp only [preimage_univ,inter_univ] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds
  have hf : q.real (univ ×ˢ (B ∆ D)) = T.measure.real (B ∆ D) := by
    have hu := h _ _ MeasurableSet.univ (hB.symmDiff hD)
    simp only [univ_inter, fun g ↦ (T.preserves g).measureReal_preimage
      (hB.symmDiff hD).nullMeasurableSet] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds
  let U := ((A ∆ C) ×ˢ (univ : Set X)) ∪ (univ ×ˢ (B ∆ D))
  have hu : q.real U ≤ T.measure.real (A ∆ C) + T.measure.real (B ∆ D) := by
    rw [← he,← hf]
    exact measureReal_union_le _ _
  let V := fun P Q : Set X ↦ ((P ×ˢ Q) ∩ {w | w.1 = w.2})
  have hsub : V A B ⊆ V C D ∪ U := by
    intro x hx
    simp only [V,U,mem_inter_iff,mem_prod,mem_ofPred_eq,mem_union,mem_univ,mem_symmDiff] at hx ⊢
    tauto
  have hsub' : V C D ⊆ V A B ∪ U := by
    intro x hx
    simp only [V,U,mem_inter_iff,mem_prod,mem_ofPred_eq,mem_union,mem_univ,mem_symmDiff] at hx ⊢
    tauto
  have h₁ := (measureReal_mono (μ := q) hsub).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := q) hsub').trans (measureReal_union_le _ _)
  change |q.real (V A B) - q.real (V C D)| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem signedRectangle_approx {σ : X → ℝ} (hm : Measurable σ) (hs : ∀ x, |σ x| = 1)
    (g : G) {A B C D : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    |signedRectangle T g σ A B - signedRectangle T g σ C D| ≤
      T.measure.real (A ∆ C) + T.measure.real (B ∆ D) := by
  have h := (T.preserves g).measurable
  have hf : Measurable (fun x ↦ σ x * σ (T.act g x)) := hm.mul (hm.comp h)
  have hb (x : X) : |σ x * σ (T.act g x)| ≤ 1 := by simp [abs_mul,hs]
  apply (signed_test_perturbation hf hb (hA.inter (h hB)) (hC.inter (h hD))).trans
  rw [← (T.preserves g).measureReal_preimage (hB.symmDiff hD).nullMeasurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [mem_symmDiff,mem_inter_iff,mem_preimage,mem_union] at hx ⊢
  tauto

theorem signedRectangle_of_dense (h : GraphRectangleLimit T t q)
    {𝒜 : Set (Set X)} (hd : T.measure.MeasureDense 𝒜)
    {a : ℕ → G} {σ : ℕ → X → ℝ} (hm : ∀ n, Measurable (σ n))
    (hs : ∀ n x, |σ n x| = 1)
    (hlim : ∀ C D : 𝒜, Tendsto (fun n ↦ signedRectangle T (a n) (σ n) C D) atTop
      (𝓝 (diagonalRectangle q C D)))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n ↦ signedRectangle T (a n) (σ n) A B) atTop
      (𝓝 (diagonalRectangle q A B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hap (P : Set X) (hp : MeasurableSet P) :
      ∃ C : 𝒜, T.measure.real (P ∆ C.val) < ε / 6 := by
    obtain ⟨C,hC,hδ⟩ := hd.approx P hp (measure_ne_top _ _) (ε / 6) (by positivity)
    refine ⟨⟨C,hC⟩, ?_⟩
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hδ
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 6)] at hh
  obtain ⟨C,hC⟩ := hap _ hA
  obtain ⟨D,hD⟩ := hap _ hB
  have hmc := hd.measurable _ C.property
  have hmd := hd.measurable _ D.property
  have hdg := h.diagonal_approx hA hB hmc hmd
  filter_upwards [Metric.tendsto_nhds.mp (hlim C D) (ε / 3) (by positivity)] with n hn
  have hsg := signedRectangle_approx (T := T) (hm n) (hs n) (a n) hA hB hmc hmd
  refine (dist_triangle4 _ (signedRectangle T (a n) (σ n) C D) (diagonalRectangle q C D) _).trans_lt ?_
  rw [dist_comm (diagonalRectangle q C.val D.val)]
  simp only [Real.dist_eq] at hn ⊢
  linarith

end LightMixing
end

/-! ## LightMixing.DegreeSigns -/

/-! # Diagonal selection of the signs in Lemma 4.3 -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [Countable G] [Infinite G] [MeasurableSpace X]
    [StandardBorelSpace X] {T : Mixing.System G X} {q : Measure (X × X)}
    [IsFiniteMeasure q] {t : ℕ → G}

/-- Lemma 4.3, tested on the indicators of all measurable rectangles. The
right side is the diagonal restriction of the limiting coupling. The squared
translation errors are integrated against the original probability. -/
theorem lemma4_3_rectangles
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g) :
    ∃ (k : ℕ → ℕ) (σ : ℕ → X → ℝ), StrictMono k ∧
      (∀ n, Measurable (σ n)) ∧ (∀ n x, |σ n x| = 1) ∧
      (∀ g, Tendsto (fun n ↦ ∫ x, (σ n (T.act g x) - σ n x) ^ 2 ∂T.measure) atTop (𝓝 0)) ∧
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ signedRectangle T (t (k n)) (σ n) A B) atTop
          (𝓝 (diagonalRectangle q A B)) := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  let _ : Nonempty 𝒜 := hd.nonempty.to_subtype
  obtain ⟨a,ha⟩ := exists_surjective_nat G
  obtain ⟨r,hr⟩ := exists_surjective_nat (𝒜 × 𝒜)
  let A := fun n ↦ (r n).1.val
  let B := fun n ↦ (r n).2.val
  let E := fun n ↦ (Finset.range (n+1)).image a
  let δ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hh (n : ℕ) : ∃ (k : ℕ) (σ : X → ℝ), n ≤ k ∧ Measurable σ ∧
      (∀ x, |σ x| = 1) ∧
      (∀ g ∈ E n, (∫ x, (σ (T.act g x) - σ x) ^ 2 ∂T.measure) < δ n) ∧
      ∀ i : Fin (n+1), |signedRectangle T (t k) σ (A i.val) (B i.val) -
        diagonalRectangle q (A i.val) (B i.val)| < δ n := by
    obtain ⟨k,hk,σ,hσ⟩ := finite_sign_selection hfree hlim ht (E n)
      (fun i : Fin (n+1) ↦ A i.val) (fun i ↦ B i.val)
      (fun i ↦ hd.measurable _ (r i.val).1.property)
      (fun i ↦ hd.measurable _ (r i.val).2.property)
      n (show 0 < δ n by unfold δ; positivity)
    exact ⟨k,σ,hk,hσ⟩
  choose k σ hk hm hs hshift hrect using hh
  obtain ⟨φ,hφ,hkφ⟩ := strictMono_subseq_of_id_le hk
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨k ∘ φ,σ ∘ φ,hkφ,fun n ↦ hm _,fun n ↦ hs _,?_,?_⟩
  · intro g
    obtain ⟨i,rfl⟩ := ha g
    have h : Tendsto (fun n ↦ ∫ x, (σ n (T.act (a i) x) - σ n x) ^ 2 ∂T.measure)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := (0 : ℝ))) hδ
      · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      filter_upwards [eventually_ge_atTop i] with n hn
      exact (hshift n (a i)
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)).le
    exact h.comp hφ.tendsto_atTop
  · have h (C D : 𝒜) : Tendsto (fun n ↦ signedRectangle T (t (k n)) (σ n) C D)
        atTop (𝓝 (diagonalRectangle q C D)) := by
      obtain ⟨i,hi⟩ := hr (C,D)
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [eventually_ge_atTop i, hδ.eventually_lt_const he] with n hn hε
      rw [Real.dist_eq]
      have h := (hrect n ⟨i,by omega⟩).trans hε
      simpa only [A,B,hi] using h
    intro C D hC hD
    exact (signedRectangle_of_dense (a := fun n ↦ t (k n)) hlim hd hm hs h hC hD).comp
      hφ.tendsto_atTop

end LightMixing
end

/-! ## LightMixing.DegreeDiagonal -/

/-! # Diagonal atom of the canonical disintegration of a limiting coupling -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {T : Mixing.System G X} {q : Measure (X × X)} [IsFiniteMeasure q] {t : ℕ → G}

theorem GraphRectangleLimit.fst (h : GraphRectangleLimit T t q) : q.fst = T.measure := by
  ext A hA
  have hu := h _ _ hA MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at hu
  have he : q.real (A ×ˢ univ) = T.measure.real A := tendsto_nhds_unique hu tendsto_const_nhds
  rw [Measure.fst_apply hA, show Prod.fst ⁻¹' A = A ×ˢ (univ : Set X) by ext; simp]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

variable [StandardBorelSpace X] [Nonempty X]

/-- The diagonal weight β of the kernel at x. -/
def diagonalAtom (q : Measure (X × X)) [IsFiniteMeasure q] (x : X) : ℝ :=
  (q.condKernel x).real {x}

theorem measurable_diagonalAtom (q : Measure (X × X)) [IsFiniteMeasure q] :
    Measurable (diagonalAtom q) := by
  have hm : MeasurableSet {z : X × X | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have he (x : X) : Prod.mk x ⁻¹' {z : X × X | z.1 = z.2} = {x} := by
    ext y
    simp [eq_comm]
  have h := Kernel.measurable_kernel_prodMk_left (κ := q.condKernel) hm
  simp_rw [he] at h
  exact h.ennreal_toReal

theorem diagonalAtom_bound (q : Measure (X × X)) [IsFiniteMeasure q] (x : X) :
    |diagonalAtom q x| ≤ 1 := by
  rw [diagonalAtom, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem GraphRectangleLimit.diagonalAtom_integral (h : GraphRectangleLimit T t q)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in A ∩ B, diagonalAtom q x ∂T.measure) = diagonalRectangle q A B := by
  let D := ((A ×ˢ B) ∩ {z : X × X | z.1 = z.2})
  have hm : MeasurableSet D := (hA.prod hB).inter (measurableSet_eq_fun measurable_fst measurable_snd)
  have he : T.measure ⊗ₘ q.condKernel = q := by rw [← h.fst,Measure.disintegrate]
  change _ = (q D).toReal
  rw [show q D = (T.measure ⊗ₘ q.condKernel) D by rw [he],Measure.compProd_apply hm,
    ← integral_toReal (Kernel.measurable_kernel_prodMk_left hm).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _),← integral_indicator (hA.inter hB)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change _ = ((q.condKernel x) (Prod.mk x ⁻¹' D)).toReal
  by_cases hx : x ∈ A ∩ B
  · have hd : Prod.mk x ⁻¹' D = {x} := by
      ext y
      simp [D,hx.1,eq_comm]
      grind
    rw [indicator_of_mem hx,hd]
    rfl
  · have hd : Prod.mk x ⁻¹' D = ∅ := by
      ext y
      simp [D]
      grind
    rw [indicator_of_notMem hx,hd,measure_empty,ENNReal.toReal_zero]

end LightMixing
end
end

/-! ## LightMixing.DegreeMultiplier -/

/-! # Multiplication operators and testing weak operator convergence on events -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X I : Type*} [CommGroup G] [MeasurableSpace X]

/-- The compact ball of contractions and uniqueness of matrix coefficients
on pairs of indicators turn rectangle convergence into WOT convergence. -/
theorem wot_of_event_coefficients (T : Mixing.System G X)
    {R : I → Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure}
    {Q : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure} {l : Filter I}
    (hb : ∀ i, ‖R i‖ ≤ 1)
    (h : ∀ A B : Set X, ∀ (hA : MeasurableSet A) (hB : MeasurableSet B),
      Tendsto (fun i ↦ inner ℂ (eventVector T hA) (R i (eventVector T hB)))
        l (𝓝 (inner ℂ (eventVector T hA) (Q (eventVector T hB))))) :
    Tendsto (fun i ↦ ContinuousLinearMapWOT.ofCLM (R i)) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM Q)) := by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  let K := {U : Lp ℂ 2 T.measure →WOT[ℂ] Lp ℂ 2 T.measure | ‖U.toCLM‖ ≤ 1}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_wot_contractions
  let F : I → K := fun i ↦ ⟨ContinuousLinearMapWOT.ofCLM (R i),hb i⟩
  let Z := (Ultrafilter.extend F p).val
  have hl : Tendsto (fun i ↦ ContinuousLinearMapWOT.ofCLM (R i)) (p : Filter I)
      (𝓝 Z) := (continuous_subtype_val.tendsto _).comp (tendsto_ultrafilterExtend F p)
  have heq : Z.toCLM - Q = 0 := by
    apply zero_of_event_coefficients T
    intro A B hA hB
    rw [sub_apply,inner_sub_right]
    apply sub_eq_zero.mpr
    exact tendsto_nhds_unique (((ContinuousLinearMapWOT.continuous_dual_apply (eventVector T hB)
      (InnerProductSpace.toDual ℂ _ (eventVector T hA))).tendsto _).comp hl)
      ((h _ _ hA hB).mono_left hp)
  rwa [← sub_eq_zero.mp heq, ContinuousLinearMapWOT.ofCLM_toCLM]

/-- Multiplication by a bounded measurable real function on complex L². -/
def realMultiplier (μ : Measure X) (f : X → ℝ) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let F := fun (v : Lp ℂ 2 μ) (x : X) ↦ (f x : ℂ) * v x
  have bound (v : Lp ℂ 2 μ) (x : X) : ‖F v x‖ ≤ ‖v x‖ := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have mem (v : Lp ℂ 2 μ) : MemLp (F v) 2 μ := (Lp.memLp v).mono
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (Eventually.of_forall (bound v))
  let M : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v ↦ (mem v).toLp (F v)
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [Lp.coeFn_add v w, (mem (v + w)).coeFn_toLp, (mem v).coeFn_toLp,
          (mem w).coeFn_toLp, Lp.coeFn_add ((mem v).toLp (F v)) ((mem w).toLp (F w))]
          with x hx ha hb hc hd
        rw [ha,hd, Pi.add_apply,hb,hc]
        unfold F
        rw [hx,Pi.add_apply,mul_add]
      map_smul' := by
        intro z v
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul z v, (mem (z • v)).coeFn_toLp,(mem v).coeFn_toLp,
          Lp.coeFn_smul z ((mem v).toLp (F v))] with x hx ha hb hc
        rw [ha,RingHom.id_apply,hc,Pi.smul_apply,hb]
        simp [F,hx,mul_left_comm] }
  exact M.mkContinuous 1 fun v ↦ by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(mem v).coeFn_toLp] with x hx
    change ‖((mem v).toLp (F v)) x‖ ≤ _
    rw [hx]
    exact bound _ _

variable {μ : Measure X} {f : X → ℝ} {hm : Measurable f} {hb : ∀ x, |f x| ≤ 1}

theorem realMultiplier_apply (v : Lp ℂ 2 μ) :
    ⇑(realMultiplier μ f hm hb v) =ᵐ[μ] fun x ↦ (f x : ℂ) * v x := by
  have h : MemLp (fun x ↦ (f x : ℂ) * v x) 2 μ := by
    apply (Lp.memLp v).mono
      ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v))
    apply Eventually.of_forall
    intro x
    change ‖(f x : ℂ) * v x‖ ≤ ‖v x‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  exact h.coeFn_toLp

theorem realMultiplier_bound (μ : Measure X) (f : X → ℝ) (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : ‖realMultiplier μ f hm hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [realMultiplier_apply (hm := hm) (hb := hb) v] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

end LightMixing
end
end

/-! ## LightMixing.DegreeSignWOT -/

/-! # Weak operator convergence of the sign conjugates -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} [IsFiniteMeasure q] {t : ℕ → G}

theorem weightedComposition_coefficient {S : X → X} (hS : MeasurePreserving S T.measure T.measure)
    {f : X → ℝ} {U : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure}
    (hu : ∀ v, ⇑(U v) =ᵐ[T.measure] fun x ↦ (f x : ℂ) * v (S x))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℂ (eventVector T hA) (U (eventVector T hB)) =
      Complex.ofReal (∫ x in A ∩ S ⁻¹' B, f x ∂T.measure) := by
  rw [L2.inner_def,← integral_complex_ofReal,← integral_indicator (hA.inter (hS.measurable hB))]
  apply integral_congr_ae
  have ha : ⇑(eventVector T hA) =ᵐ[T.measure] A.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have hb : ⇑(eventVector T hB) =ᵐ[T.measure] B.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [ha,hS.quasiMeasurePreserving.ae hb,hu (eventVector T hB)] with x hx hy hz
  change inner ℂ (eventVector T hA x) (U (eventVector T hB) x) = _
  change eventVector T hB (S x) = B.indicator _ (S x) at hy
  rw [hx,hz,hy]
  by_cases h : x ∈ A <;> by_cases h' : S x ∈ B <;> simp [RCLike.inner_apply,h,h']

/-- Conjugate a Koopman operator by real sign multiplication. -/
def signConjugate (T : Mixing.System G X) (a : G) (σ : X → ℝ) (hm : Measurable σ)
    (hs : ∀ x, |σ x| = 1) : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure :=
  let M := realMultiplier T.measure σ hm fun x ↦ (hs x).le
  M.comp ((T.koopmanRep a).toContinuousLinearEquiv.toContinuousLinearMap.comp M)

theorem signConjugate_bound (a : G) (σ : X → ℝ) (hm : Measurable σ) (hs : ∀ x, |σ x| = 1) :
    ‖signConjugate T a σ hm hs‖ ≤ 1 := by
  let M := realMultiplier T.measure σ hm fun x ↦ (hs x).le
  have h (v : Lp ℂ 2 T.measure) : ‖M v‖ ≤ ‖v‖ := by
    simpa using M.le_of_opNorm_le (realMultiplier_bound _ _ _ _) v
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change ‖M (T.koopmanRep a (M v))‖ ≤ ‖v‖
  apply (h _).trans
  rw [LinearIsometryEquiv.norm_map]
  exact h v

theorem signConjugate_coefficient (a : G) (σ : X → ℝ) (hm : Measurable σ)
    (hs : ∀ x, |σ x| = 1) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℂ (eventVector T hA) (signConjugate T a σ hm hs (eventVector T hB)) =
      (signedRectangle T a σ A B : ℂ) := by
  let M := realMultiplier T.measure σ hm fun x ↦ (hs x).le
  refine weightedComposition_coefficient (T.preserves a) (U := signConjugate T a σ hm hs)
    (f := fun x ↦ σ x * σ (T.act a x)) ?_ hA hB
  intro v
  have h (v : Lp ℂ 2 T.measure) :
      ⇑(M v) =ᵐ[T.measure] fun x ↦ (σ x : ℂ) * v x := realMultiplier_apply _
  have hK : ⇑(T.koopmanRep a (M v)) =ᵐ[T.measure] fun x ↦ M v (T.act a x) :=
    Lp.coeFn_compMeasurePreserving _ (T.preserves a)
  filter_upwards [h (T.koopmanRep a (M v)),hK,(T.preserves a).quasiMeasurePreserving.ae
    (h v)] with x hx hy hz
  change M (T.koopmanRep a (M v)) x = ((σ x * σ (T.act a x) : ℝ) : ℂ) * v (T.act a x)
  change M v (T.act a x) = _ at hz
  rw [hx,hy,hz,Complex.ofReal_mul,mul_assoc]

variable [Countable G] [Infinite G] [StandardBorelSpace X] [Nonempty X]

/-- Lemma 4.3. The left side converges in the weak operator topology on complex
L², and β is the singleton mass of the disintegrated graph limit. -/
theorem lemma4_3
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g) :
    ∃ (k : ℕ → ℕ) (σ : ℕ → X → ℝ) (hm : ∀ n, Measurable (σ n))
      (hs : ∀ n x, |σ n x| = 1), StrictMono k ∧
      (∀ g, Tendsto (fun n ↦ ∫ x, (σ n (T.act g x) - σ n x) ^ 2 ∂T.measure) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM
        (signConjugate T (t (k n)) (σ n) (hm n) (hs n))) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (realMultiplier T.measure (diagonalAtom q)
            (measurable_diagonalAtom _) (diagonalAtom_bound _)))) := by
  obtain ⟨k,σ,hk,hm,hs,hg,hr⟩ := lemma4_3_rectangles hfree hlim ht
  refine ⟨k,σ,hm,hs,hk,hg,wot_of_event_coefficients T (fun _ ↦ signConjugate_bound _ _ _ _) ?_⟩
  intro A B hA hB
  simp_rw [signConjugate_coefficient _ _ _ _ hA hB]
  rw [weightedComposition_coefficient (MeasurePreserving.id T.measure)
    (f := diagonalAtom q) (fun _ ↦ realMultiplier_apply _) hA hB,preimage_id,
    hlim.diagonalAtom_integral hA hB]
  exact (Complex.continuous_ofReal.tendsto _).comp (hr _ _ hA hB)

end LightMixing
end
end
