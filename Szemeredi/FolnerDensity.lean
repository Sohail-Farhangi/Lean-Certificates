module
public import Szemeredi.FolnerSets
public import Szemeredi.ReiterTranslation
public import Szemeredi.WAPGroup

/-! # Agreement with upper Banach density via left Følner sequences -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction Classical symmDiff
namespace Szemeredi.Amenable.Folner

variable {G : Type*} [Group G]

def frequency (B : Set G) (F : Finset G) : ℝ :=
  ((F.filter (· ∈ B)).card : ℝ) / F.card

omit [Group G] in
theorem freq_nonneg (B : Set G) (F : Finset G) : 0 ≤ frequency B F := by
  unfold frequency
  positivity

omit [Group G] in
theorem freq_le_one (B : Set G) (F : Finset G) (hF : F.Nonempty) : frequency B F ≤ 1 := by
  have hh : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  rw [frequency,div_le_iff₀ hh,one_mul]
  exact_mod_cast Finset.card_filter_le F _

def right (F : Finset G) (t : G) : Finset G := F.image (· * t)

theorem right_card (F : Finset G) (t : G) : (right F t).card = F.card :=
  Finset.card_image_of_injective _ (mul_left_injective t)

def upper (B : Set G) : ℝ := sSup {d : ℝ | ∃ F : ℕ → Finset G, IsSequence F ∧
  limsup (fun n => frequency B (F n)) atTop = d}

theorem right_boundary (s : G) (F : Finset G) (t : G) :
    boundary s (right F t) = right (boundary s F) t := by
  unfold boundary moved right
  rw [Finset.image_sdiff _ _ (mul_left_injective t), Finset.image_image, Finset.image_image]
  simp only [Function.comp_def,mul_assoc]

theorem iff_symmDiff (F : ℕ → Finset G) : IsSequence F ↔
    (∀ n, (F n).Nonempty) ∧ ∀ s : G,
      Tendsto (fun n => ((symmDiff (moved s (F n)) (F n)).card : ℝ)/(F n).card)
        atTop (𝓝 0) := by
  have he (s : G) (E : Finset G) : ((symmDiff (moved s E) E).card : ℝ)/E.card =
      2 * (((boundary s E).card : ℝ)/E.card) := by
    have hd : Disjoint (moved s E \ E) (E \ moved s E) :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [Finset.symmDiff_def,Finset.card_union_of_disjoint hd,Nat.cast_add,reverse_card,boundary]
    ring
  simp_rw [he]
  refine and_congr_right fun _ => forall_congr' fun s => ⟨fun h => ?_,fun h => ?_⟩
  · simpa only [mul_zero] using h.const_mul (2:ℝ)
  simpa only [← mul_assoc,show (2:ℝ)⁻¹ * 2 = 1 by norm_num,one_mul,mul_zero] using
    h.const_mul ((2:ℝ)⁻¹)

variable {F : ℕ → Finset G}

theorem IsSequence.translate (h : IsSequence F) (t : ℕ → G) :
    IsSequence (fun n => right (F n) (t n)) := by
  refine ⟨fun n => (h.1 n).image _, fun s => ?_⟩
  simp_rw [right_boundary,right_card]
  exact h.2 s

theorem IsSequence.subseq (h : IsSequence F) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    IsSequence (fun n => F (k n)) :=
  ⟨fun n => h.1 (k n),fun s => (h.2 s).comp hk⟩

variable [TopologicalSpace G] [DiscreteTopology G]

omit [Group G] in
theorem average_ind (B : Set G) (E : Finset G) (h : E.Nonempty) :
    (Ryll.average E h).M (ind B) = frequency B E := by
  change (∑ x ∈ E, ind B x) / E.card = _
  simp only [ind_apply,Set.indicator_apply,Pi.one_apply,Finset.sum_boole,frequency]

theorem average_bound (E : Finset G) (h : E.Nonempty) (s : G) (f : G →ᵇ ℝ) :
    ‖(Ryll.average E h).M (tr s f) - (Ryll.average E h).M f‖ ≤
      (2 * ‖f‖) * (((boundary s E).card : ℝ)/E.card) := by
  have hb (D : Finset G) : ‖∑ x ∈ D, f x‖ ≤ (D.card : ℝ) * ‖f‖ := by
    apply le_trans (norm_sum_le D f)
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := D) fun x _ => f.norm_coe_le_norm x
  have he : (∑ x ∈ E, tr s f x) = ∑ x ∈ moved s E, f x := by
    rw [moved,Finset.sum_image (mul_right_injective s).injOn]
    rfl
  change ‖(∑ x ∈ E, tr s f x) / E.card - (∑ x ∈ E, f x) / E.card‖ ≤ _
  rw [he,← sub_div,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_inter_add_sum_sdiff (moved s E) E f,
      ← Finset.sum_inter_add_sum_sdiff E (moved s E) f,Finset.inter_comm,add_sub_add_left_eq_sub]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (hb _) (hb _))
  rw [reverse_card,boundary]
  exact le_of_eq (by ring)

theorem IsSequence.mean (h : IsSequence F) :
    ∃ m : LeftMean G, ∀ f : G →ᵇ ℝ, Tendsto
      (fun n => (Ryll.average (F n) (h.1 n)).M f) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (m.M f)) := by
  obtain ⟨q,hq⟩ := ultralimit_means (fun n => Ryll.average (F n) (h.1 n)) (Ultrafilter.of atTop)
  refine ⟨⟨q, fun s f => ?_⟩,hq⟩
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((hq (tr s f)).sub (hq f))
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have ht := (h.2 s).const_mul (2 * ‖f‖)
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => average_bound _ _ _ _) ht

variable [Countable G]

theorem IsSequence.limsup_le (h : IsSequence F) (B : Set G) :
    limsup (fun n => frequency B (F n)) atTop ≤ dmp B := by
  by_contra! hc
  obtain ⟨b,hb,hc'⟩ := exists_between hc
  have hs := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le _ (fun n => freq_nonneg B (F n))) hc'
  choose k hk hbk using frequently_atTop.mp hs
  have ht := h.subseq (tendsto_atTop_mono hk tendsto_id)
  obtain ⟨m,hm⟩ := ht.mean
  apply hb.not_ge
  apply le_trans _ (leftMean_le_dmp m B)
  apply ge_of_tendsto (hm (ind B))
  exact Eventually.of_forall fun n => by
    rw [average_ind]
    exact (hbk n).le

def uniform (E : Finset G) (h : E.Nonempty) : Reiter.Weight G where
  support := E
  w := fun s => if s ∈ E then (E.card : ℝ)⁻¹ else 0
  nonneg s := by split <;> positivity
  outside s hs := by simp [hs]
  total := by
    have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
    simp [Finset.sum_ite_of_true fun _ hx => hx, hc]

theorem translate_lower (B : Set G) (E : Finset G) (h : E.Nonempty) :
    ∃ t : G, dmp B ≤ frequency B (right E t) := by
  obtain ⟨t,ht⟩ := (uniform E h).choose_right B
  refine ⟨t,ht.trans_eq ?_⟩
  rw [← average_ind B (right E t) (h.image (· * t))]
  let p := uniform E h
  change (∑ x ∈ (p.right t).support, (p.right t).w x * ind B x) =
    (∑ x ∈ right E t, ind B x) / (right E t).card
  rw [p.right_sum t (ind B), right_card, right, Finset.sum_image (mul_left_injective t).injOn,
    div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [p,uniform,hx]

theorem IsSequence.attaining (h : IsSequence F) (B : Set G) :
    ∃ t : ℕ → G, (∀ n, dmp B ≤ frequency B (right (F n) (t n))) ∧
      Tendsto (fun n => frequency B (right (F n) (t n))) atTop (𝓝 (dmp B)) := by
  choose t ht using fun n => translate_lower B (F n) (h.1 n)
  have hh := h.translate t
  refine ⟨t,ht,tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩⟩
  · exact Eventually.of_forall fun n => hb.trans_le (ht n)
  apply (limsup_le_iff (isCoboundedUnder_le_of_le _ fun n => freq_nonneg B (right (F n) (t n)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
      freq_le_one B _ (hh.1 n)))).mp (hh.limsup_le B) b hb

theorem dmp_eq_upper (ha : Nonempty (LeftMean G)) (B : Set G) : dmp B = upper B := by
  obtain ⟨F,h⟩ := exists_sequence ha.some
  obtain ⟨t,_,ht⟩ := h.attaining B
  have hm : IsGreatest {d : ℝ | ∃ E : ℕ → Finset G, IsSequence E ∧
      limsup (fun n => frequency B (E n)) atTop = d} (dmp B) := by
    refine ⟨⟨_,h.translate t,ht.limsup_eq⟩,?_⟩
    rintro _ ⟨E,hE,rfl⟩
    exact hE.limsup_le B
  exact hm.csSup_eq.symm

theorem upperBanach_eq_upper (ha : Nonempty (LeftMean G)) (B : Set G) :
    upperBanach B = upper B :=
  (dmp_eq_upperBanach ha B).symm.trans (dmp_eq_upper ha B)

end Szemeredi.Amenable.Folner
