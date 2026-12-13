module

public import Szemeredi.Tree
public import Mathlib.Probability.Independence.Basic

/-! # Recurrence of finite independent label patterns, including on prescribed rays -/
@[expose] public section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
namespace Szemeredi.Tree

variable {Ω G α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Group G]

theorem trial_success (E : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (E n))
    (hi : iIndepSet E μ) {p : ℝ} (hp : 0 < p) (h : ∀ n, μ.real (E n) = p) :
    ∀ᵐ ω ∂μ, ∃ n, ω ∈ E n := by
  have hle : 0 ≤ 1-p := sub_nonneg.mpr ((h 0).symm.le.trans measureReal_le_one)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hle (by linarith))
    (Eventually.of_forall fun n => ?_)
  have he := (iIndepSet_iff E μ).mp hi (Finset.range n) (f := fun i => (E i)ᶜ)
    (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl)
  apply (measureReal_mono (μ := μ) (s₁ := {ω | ¬ ∃ i, ω ∈ E i})
    (s₂ := ⋂ i ∈ Finset.range n, (E i)ᶜ)
    (fun ω hω => mem_iInter₂.mpr fun i _ hiω => hω ⟨i,hiω⟩)).trans
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,probReal_compl_eq_one_sub (hm _),h,
    Finset.prod_const,Finset.card_range,le_refl]

/-- Infinitely many pairwise disjoint placements of one finite window, with prescribed
multipliers in any fixed infinite set. -/
theorem placements (F : Finset G) {T : Set G} (hT : T.Infinite) :
    ∃ t : ℕ → G, (∀ n, t n ∈ T) ∧
      Function.Injective (fun p : ℕ × ↥F => p.2.val * t p.1) := by
  classical
  let R (t u : G) := ∀ a ∈ F, ∀ b ∈ F, a*t ≠ b*u
  have step : ∀ s : Finset G, (∀ t ∈ s, t ∈ T) → ∃ u ∈ T, ∀ t ∈ s, R t u := by
    intro s _
    let L := s.biUnion (fun t => (F ×ˢ F).image (fun p => p.2⁻¹ * (p.1 * t)))
    obtain ⟨u,hu,hl⟩ := hT.exists_notMem_finset L
    refine ⟨u,hu,fun t ht a ha b hb he => ?_⟩
    exact hl (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr
      ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp [he]⟩⟩)
  obtain ⟨t,ht,hr⟩ := exists_seq_of_forall_finset_exists (· ∈ T) R step
  refine ⟨t,ht,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change x.val*t i = y.val*t j at h
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact (hr i j h' _ x.property _ y.property h).elim
  · exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
  · exact (hr j i h' _ y.property _ x.property h.symm).elim

variable {U : G → Ω → ℝ}

/-- The only marginal law needed for the density and coset assertions is the fair
threshold at one half. In particular, the argument needs no no-ties assumption. -/
structure FairLabels (U : G → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ g, Measurable (U g)
  indep : iIndepFun U μ
  fair : ∀ g, μ.real (U g ⁻¹' Iio (1/2)) = 1/2

theorem FairLabels.pattern (h : FairLabels U μ) (F : Finset G) (L : Set G)
    {T : Set G} (hT : T.Infinite) :
    ∀ᵐ ω ∂μ, ∃ t ∈ T, ∀ x ∈ F, (U (x*t) ω < 1/2 ↔ x ∈ L) := by
  classical
  obtain ⟨t,ht,hj⟩ := placements F hT
  let J (x : ↥F) := if x.val ∈ L then Iio (1/2 : ℝ) else (Iio (1/2 : ℝ))ᶜ
  have hm : ∀ x, MeasurableSet (J x) := by
    intro x
    unfold J
    split
    · exact measurableSet_Iio
    · exact measurableSet_Iio.compl
  let A (n : ℕ) (x : ↥F) := U (x.val * t n) ⁻¹' J x
  let E (n : ℕ) := ⋂ x, A n x
  have hA (n : ℕ) (x : ↥F) : μ.real (A n x) = 1/2 := by
    unfold A J
    split
    · exact h.fair _
    · rw [Set.preimage_compl,probReal_compl_eq_one_sub (measurableSet_Iio.preimage
        (h.measurable _)),h.fair]
      norm_num
  have hE (n : ℕ) : MeasurableSet (E n) := MeasurableSet.iInter
    (fun x => (hm x).preimage (h.measurable _))
  have hs (s : Finset ℕ) : μ (⋂ n ∈ s, E n) = ∏ n ∈ s, ∏ x : ↥F, μ (A n x) := by
    have he : (⋂ n ∈ s, E n) =
        ⋂ p ∈ s ×ˢ (Finset.univ : Finset ↥F), A p.1 p.2 := by
      ext ω
      simp [E]
      exact ⟨fun h i x hx hi => h i hi x hx,fun h i hi x hx => h i x hx hi⟩
    rw [he]
    have hi := h.indep.precomp hj
    have he' := hi.measure_inter_preimage_eq_mul (s ×ˢ (Finset.univ : Finset ↥F))
        (sets := fun p => J p.2) (fun p _ => hm p.2)
    rw [Finset.prod_product] at he'
    exact he'
  have hsingle (n : ℕ) : μ (E n) = ∏ x : ↥F, μ (A n x) := by
    simpa using hs {n}
  have hI : iIndepSet E μ := by
    apply (iIndepSet_iff_meas_biInter hE).mpr
    intro s
    simp_rw [hs,hsingle]
  have hP (n : ℕ) : μ.real (E n) = (1/2 : ℝ)^F.card := by
    rw [measureReal_def, hsingle, ENNReal.toReal_prod]
    simp only [← measureReal_def,hA,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  filter_upwards [trial_success E hE hI (by positivity) hP] with ω hω
  obtain ⟨n,hn⟩ := hω
  refine ⟨t n,ht n,fun x hx => ?_⟩
  have hw := mem_iInter.mp hn ⟨x,hx⟩
  by_cases hl : x ∈ L
  · simpa [A,J,hl] using hw
  · simpa [A,J,hl] using hw

theorem FairLabels.universal [Countable G] [Infinite G] (h : FairLabels U μ) :
    ∀ᵐ ω ∂μ, Universal (fun x => U x ω) := by
  classical
  simp only [Universal,ae_all_iff]
  intro L W hd
  filter_upwards [h.pattern (L ∪ W) (L : Set G) Set.infinite_univ] with ω hω
  obtain ⟨t,_,ht⟩ := hω
  exact ⟨t, fun x hx => (ht x (Finset.mem_union_left _ hx)).mpr hx,
    fun x hx => le_of_not_gt fun hx' => Finset.disjoint_left.mp hd
      ((ht x (Finset.mem_union_right _ hx)).mp hx') hx⟩

attribute [local instance] wordCountable

variable [Fintype α] [Nonempty α] {V : FreeGroup α → Ω → ℝ}

theorem FairLabels.density (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, dmp (minima (fun x => V x ω)) = 1/2 ∧
      ∀ C, C ∈ hull (minima (fun x => V x ω)) ↔ Independent {x | C x = true} := by
  classical
  let _ : Infinite (FreeGroup α) := Infinite.of_surjective FreeGroup.norm FreeGroup.norm_surjective
  filter_upwards [h.universal] with ω hω
  exact ⟨Tree.density hω,hull_iff hω⟩

omit [Fintype α] [Nonempty α] in
theorem ray_infinite (w a : FreeGroup α) (ha : a ≠ 1) :
    (Set.range (fun n : ℕ => w*a^n)).Infinite := by
  classical
  intro h
  let F := h.toFinset
  let n := F.sup FreeGroup.norm + w.norm + 1
  have h₁ : w*a^n ∈ F := h.mem_toFinset.mpr ⟨n,rfl⟩
  have h₂ := Finset.le_sup (f := FreeGroup.norm) h₁
  have h₃ := Annuli.power_length ha n
  have h₄ := FreeGroup.norm_mul_le w⁻¹ (w*a^n)
  rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₄
  unfold n at *
  omega

theorem FairLabels.escape (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, ∀ w a : FreeGroup α, a ≠ 1 →
      ∃ n : ℕ, w*a^n ∉ minima (fun x => V x ω) := by
  classical
  simp only [ae_all_iff]
  intro w a ha
  obtain ⟨b⟩ := ‹Nonempty α›
  filter_upwards [h.pattern {1,of b} {of b} (ray_infinite w a ha)] with ω hω
  obtain ⟨_,⟨n,rfl⟩,ht⟩ := hω
  have hl := (ht (of b) (by simp)).mpr (Set.mem_singleton _)
  have hh := (ht 1 (by simp)).not.mpr (show 1 ∉ ({of b} : Set (FreeGroup α)) from
    (of_ne_one b).symm)
  rw [one_mul] at hh
  exact ⟨n,fun hn => hh ((hn b).1.trans hl)⟩

/-- Joint conclusion, in particular for the free group on two generators. -/
theorem FairLabels.density_no_coset (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, dmp (minima (fun x => V x ω)) = 1/2 ∧
      ∀ (w : FreeGroup α) (H : Subgroup (FreeGroup α)), H ≠ ⊥ →
        ∃ x ∈ H, w*x ∉ minima (fun y => V y ω) := by
  filter_upwards [h.density,h.escape] with ω hω he
  refine ⟨hω.1,fun w H hH => ?_⟩
  obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  obtain ⟨n,hn⟩ := he w a.val (fun he' => ha (Subtype.ext he'))
  exact ⟨a.val ^ n,H.pow_mem a.property n,hn⟩

end Szemeredi.Tree
