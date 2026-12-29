module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Order.Zorn

@[expose] public section

/-! ## LightMixing.PackingMaximal -/

/-! # Maximal partial matchings below two prescribed marginals

We use the order on finite measures. The supremum of a chain is computed
on measurable sets, so both marginal bounds and absolute continuity persist.
-/
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LightMixing.Packing

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem sup_sum {f : ι → ℕ → ℝ≥0∞} (h : Directed (· ≤ ·) f) (s : Finset ℕ) :
    ∑ a ∈ s, ⨆ i, f i a = ⨆ i, ∑ a ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih]
    apply ENNReal.iSup_add_iSup
    intro i j
    obtain ⟨k,hik,hjk⟩ := h i j
    exact ⟨k,add_le_add (hik a) (Finset.sum_le_sum fun n _ ↦ hjk n)⟩

private theorem sup_tsum {f : ι → ℕ → ℝ≥0∞} (h : Directed (· ≤ ·) f) :
    ∑' a, ⨆ i, f i a = ⨆ i, ∑' a, f i a := by
  simp only [ENNReal.tsum_eq_iSup_sum, sup_sum h]
  exact iSup_comm

theorem chain_measure (c : Set (Measure X)) (hc : IsChain (· ≤ ·) c) :
    ∃ ρ : Measure X, ∀ A : Set X, MeasurableSet A → ρ A = ⨆ μ : c, μ.val A := by
  let m := fun A : Set X ↦ fun _ : MeasurableSet A ↦ ⨆ μ : c, μ.val A
  have h0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hU : ∀ ⦃f : ℕ → Set X⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i) := by
    intro f hf hd
    simp only [m,measure_iUnion hd hf]
    symm
    apply sup_tsum (f := fun μ : c ↦ fun i ↦ μ.val (f i))
    intro μ ν
    obtain ⟨ρ,hρ,hμ,hν⟩ := hc.directedOn μ.val μ.property ν.val ν.property
    exact ⟨⟨ρ,hρ⟩,fun i ↦ hμ (f i),fun i ↦ hν (f i)⟩
  exact ⟨Measure.ofMeasurable m h0 hU, fun A hA ↦ Measure.ofMeasurable_apply _ hA⟩

def admissible (r : Measure (X × Y)) (u : Measure X) (v : Measure Y) :
    Set (Measure (X × Y)) := {θ | θ ≪ r ∧ θ.fst ≤ u ∧ θ.snd ≤ v}

theorem maximal_matching (r : Measure (X × Y)) (u : Measure X) (v : Measure Y) :
    ∃ θ, Maximal (· ∈ admissible r u v) θ := by
  apply zorn_le₀
  intro c hsub hc
  obtain ⟨ρ,hρ⟩ := chain_measure c hc
  refine ⟨ρ,⟨?_,?_,?_⟩,?_⟩
  · apply Measure.AbsolutelyContinuous.mk
    intro A hA hr
    rw [hρ A hA]
    exact nonpos_iff_eq_zero.mp (iSup_le fun μ ↦
      le_of_eq ((hsub μ.property).1 hr))
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.fst_apply hA, hρ _ (measurable_fst hA)]
    exact iSup_le fun μ ↦ (Measure.fst_apply (ρ := μ.val) hA).ge.trans
      ((hsub μ.property).2.1 A)
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.snd_apply hA, hρ _ (measurable_snd hA)]
    exact iSup_le fun μ ↦ (Measure.snd_apply (ρ := μ.val) hA).ge.trans
      ((hsub μ.property).2.2 A)
  · intro μ hμ
    apply Measure.le_iff.mpr
    intro A hA
    rw [hρ A hA]
    exact le_iSup (fun ν : c ↦ ν.val A) ⟨μ,hμ⟩

end LightMixing.Packing
end
end

/-! ## LightMixing.Packing -/

/-! # Exact marginal matching for a rectangle-positive reference coupling

This version of the packing step in Lemma 2.6 uses a maximal partial coupling.
If mass is missing, both residual densities are bounded below on some sets
of positive reference measure. A small multiple of the restriction to the
resulting rectangle strictly extends the partial coupling.
-/

section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace LightMixing.Packing
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def RectPositive (r : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B → 0 < μ A → 0 < ν B → 0 < r (A ×ˢ B)

private theorem lower_piece {u μ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure u]
    (ha : u ≪ μ) (hu : 0 < u univ) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧
      ∃ c : ℝ≥0∞, 0 < c ∧ ∀ E, MeasurableSet E → c * μ (E ∩ A) ≤ u E := by
  let A (n : ℕ) := {x | (n : ℝ≥0∞)⁻¹ < u.rnDeriv μ x}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv u μ)
  have he : ∃ n, 0 < μ (A n) := by
    by_contra! h
    have hz : u (⋃ n, A n) = 0 := ha (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (h n))
    have hall : (univ : Set X) ≤ᵐ[u] (⋃ n, A n) := by
      filter_upwards [Measure.rnDeriv_pos ha] with x hx
      intro _
      exact mem_iUnion.mpr (ENNReal.exists_inv_nat_lt hx.ne')
    exact hu.ne' (measure_mono_ae hall |>.trans_eq hz |>.antisymm zero_le)
  obtain ⟨n,hn⟩ := he
  refine ⟨A n,hA n,hn,(n : ℝ≥0∞)⁻¹,ENNReal.inv_pos.mpr (by finiteness),?_⟩
  intro E hE
  calc
    _ = ∫⁻ _ in E ∩ A n, (n : ℝ≥0∞)⁻¹ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in E ∩ A n, u.rnDeriv μ x ∂μ :=
      setLIntegral_mono' (hE.inter (hA n)) fun x hx ↦ le_of_lt hx.2
    _ = u (E ∩ A n) := Measure.setLIntegral_rnDeriv ha _
    _ ≤ u E := measure_mono inter_subset_left

variable {r : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem increment (hf : r.fst = μ) (hs : r.snd = ν) (hr : RectPositive r μ ν)
    {u : Measure X} {v : Measure Y} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (ha : u ≪ μ) (hb : v ≪ ν) (hu : 0 < u univ) (hv : 0 < v univ) :
    ∃ δ ∈ admissible r u v, 0 < δ univ := by
  obtain ⟨A,hA,ha',a,hap,h₁⟩ := lower_piece ha hu
  obtain ⟨B,hB,hb',b,hbp,h₂⟩ := lower_piece hb hv
  let c := min a b
  refine ⟨c • r.restrict (A ×ˢ B),⟨Measure.absolutelyContinuous_restrict.smul_left c,?_,?_⟩,?_⟩
  · apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.fst_apply hE, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurable_fst hE)]
    apply le_trans _ (h₁ E hE)
    apply mul_le_mul' (min_le_left a b)
    rw [← hf, Measure.fst_apply (hE.inter hA)]
    exact measure_mono fun _ hx ↦ ⟨hx.1,hx.2.1⟩
  · apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.snd_apply hE, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurable_snd hE)]
    apply le_trans _ (h₂ E hE)
    apply mul_le_mul' (min_le_right a b)
    rw [← hs, Measure.snd_apply (hE.inter hB)]
    exact measure_mono fun _ hx ↦ ⟨hx.1,hx.2.2⟩
  · rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (lt_min hap hbp).ne' (hr A B hA hB ha' hb').ne'

/-- Exact matching, with no boundedness assumption on the target densities. -/
theorem exact_marginals (hf : r.fst = μ) (hs : r.snd = ν) (hr : RectPositive r μ ν)
    {u : Measure X} {v : Measure Y} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (ha : u ≪ μ) (hb : v ≪ ν) (he : u univ = v univ) :
    ∃ θ : Measure (X × Y), θ ≪ r ∧ θ.fst = u ∧ θ.snd = v := by
  obtain ⟨θ,⟨hθ,hfθ,hsθ⟩,hmax⟩ := maximal_matching r u v
  have := isFiniteMeasure_of_le u hfθ
  have := isFiniteMeasure_of_le v hsθ
  have hmass : θ univ = u univ := by
    have hle := hfθ univ
    rw [Measure.fst_univ] at hle
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have := isFiniteMeasure_of_le u (Measure.sub_le (ν := θ.fst))
    have := isFiniteMeasure_of_le v (Measure.sub_le (ν := θ.snd))
    have hu : 0 < (u - θ.fst) univ := by
      rw [Measure.sub_apply MeasurableSet.univ hfθ, Measure.fst_univ]
      exact tsub_pos_of_lt hlt
    have hv : 0 < (v - θ.snd) univ := by
      rw [Measure.sub_apply MeasurableSet.univ hsθ, Measure.snd_univ, ← he]
      exact tsub_pos_of_lt hlt
    obtain ⟨δ,⟨hd,hd₁,hd₂⟩,hp⟩ := increment hf hs hr
      (Measure.sub_le.absolutelyContinuous.trans ha)
      (Measure.sub_le.absolutelyContinuous.trans hb) hu hv
    have hin : δ + θ ∈ admissible r u v := by
      refine ⟨?_,?_,?_⟩
      · intro E hE
        rw [Measure.add_apply,hd hE,hθ hE, add_zero]
      · rw [Measure.fst_add]
        exact (add_le_add_left hd₁ θ.fst).trans_eq (Measure.sub_add_cancel_of_le hfθ)
      · rw [Measure.snd_add]
        exact (add_le_add_left hd₂ θ.snd).trans_eq (Measure.sub_add_cancel_of_le hsθ)
    have h := hmax hin (show θ ≤ δ + θ from fun E ↦ by rw [Measure.add_apply]; exact le_add_self)
    have htop : θ univ ≠ ⊤ := by rw [← Measure.fst_univ]; exact measure_ne_top _ _
    have hm := h univ
    rw [Measure.add_apply,add_comm] at hm
    exact (not_lt_of_ge hm) (by simpa only [add_zero] using ENNReal.add_lt_add_left htop hp)
  exact ⟨θ,hθ,Measure.eq_of_le_of_measure_univ_eq hfθ (Measure.fst_univ.trans hmass),
    Measure.eq_of_le_of_measure_univ_eq hsθ (Measure.snd_univ.trans (hmass.trans he))⟩

end LightMixing.Packing
end
end

/-! ## LightMixing.PackingFinite -/

/-! # Matching finitely many events

Split the first marginal once for each additional event. On every atom the
second marginal is proportional to the target measure. This simultaneously
matches all measurable events in the second variable. -/

section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff Topology

namespace LightMixing.Packing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {r : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

private theorem split_rect {u : Measure X} {A : Set X} {B : Set Y}
    {ρ σ : Measure (X × Y)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : ρ.fst = u.restrict A) (hs : ρ.snd = (u.restrict A) univ • ν)
    (hg : σ.fst = u.restrict Aᶜ) :
    (ρ + σ) (A ×ˢ B) = u A * ν B := by
  have h0 : σ (A ×ˢ B) = 0 := by
    apply measure_mono_null (show A ×ˢ B ⊆ Prod.fst ⁻¹' A from fun _ hx ↦ hx.1)
    rw [← Measure.fst_apply hA, hg, Measure.restrict_apply hA, inter_compl_self, measure_empty]
  have h1 : (A ×ˢ B) =ᵐ[ρ] (Prod.snd ⁻¹' B) := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (fun _ hx ↦ (hx.2 hx.1.2).elim) (measure_empty (μ := ρ))
    · apply measure_mono_null (show (Prod.snd ⁻¹' B) \ (A ×ˢ B) ⊆ Prod.fst ⁻¹' (Aᶜ)
        from fun _ hx hxA ↦ hx.2 ⟨hxA,hx.1⟩)
      rw [← Measure.fst_apply hA.compl, hf, Measure.restrict_apply hA.compl,
        compl_inter_self, measure_empty]
  rw [Measure.add_apply,h0,add_zero,measure_congr h1,← Measure.snd_apply hB,
    hs,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem finite_match (hf : r.fst = μ) (hs : r.snd = ν) (hr : RectPositive r μ ν)
    (s : Finset (Set X)) (hm : ∀ A ∈ s, MeasurableSet A)
    {u : Measure X} [IsFiniteMeasure u] (ha : u ≪ μ) :
    ∃ θ : Measure (X × Y), θ ≪ r ∧ θ.fst = u ∧ θ.snd = u univ • ν ∧
      ∀ A ∈ s, ∀ B : Set Y, MeasurableSet B → θ (A ×ˢ B) = u A * ν B := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have he : u univ = (u univ • ν) univ := by rw [Measure.smul_apply, smul_eq_mul,
      measure_univ (μ := ν), mul_one]
    have : IsFiniteMeasure (u univ • ν) := ⟨by rw [← he]; exact measure_lt_top u univ⟩
    obtain ⟨θ,hθ,h₁,h₂⟩ := exact_marginals hf hs hr ha
      (Measure.AbsolutelyContinuous.rfl.smul_left _) he
    exact ⟨θ,hθ,h₁,h₂,by simp⟩
  | @insert A s _ ih =>
    have hA := hm A (Finset.mem_insert_self _ _)
    have hm' := fun a ha' ↦ hm a (Finset.mem_insert_of_mem (b := A) ha')
    obtain ⟨ρ,hρ,fρ,sρ,pρ⟩ := ih hm' (u := u.restrict A)
      (Measure.absolutelyContinuous_restrict.trans ha)
    obtain ⟨σ,hσ,fσ,sσ,pσ⟩ := ih hm' (u := u.restrict Aᶜ)
      (Measure.absolutelyContinuous_restrict.trans ha)
    refine ⟨ρ + σ,hρ.add_left hσ,?_,?_,?_⟩
    · rw [Measure.fst_add, fρ, fσ, Measure.restrict_add_restrict_compl hA]
    · rw [Measure.snd_add, sρ, sσ, ← add_smul, ← Measure.add_apply,
        Measure.restrict_add_restrict_compl hA]
    · intro E hE B hB
      rcases Finset.mem_insert.mp hE with rfl|he
      · exact split_rect hA hB fρ sρ fσ
      · rw [Measure.add_apply,pρ E he B hB,pσ E he B hB,← add_mul,← Measure.add_apply,
          Measure.restrict_add_restrict_compl hA]

end LightMixing.Packing
end
end

/-! ## LightMixing.PackingLimit -/

/-! # Rectangle convergence for absolutely continuous couplings (Lemma 2.6) -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

namespace LightMixing.Packing
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {r : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem prob_of_fst (hf : r.fst = μ) : IsProbabilityMeasure r := by
  constructor
  rw [← Measure.fst_univ, hf, measure_univ]

private theorem close_rect (hf : r.fst = μ) {A C : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hB : MeasurableSet B) :
    dist (r.real (A ×ˢ B)) (r.real (C ×ˢ B)) ≤ μ.real (A ∆ C) := by
  have := prob_of_fst hf
  rw [Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (hA.prod hB).nullMeasurableSet (hC.prod hB).nullMeasurableSet).trans ?_
  rw [Measure.real_def μ, ← hf, Measure.fst_apply (hA.symmDiff hC)]
  refine measureReal_mono ?_
  rintro ⟨x,y⟩ (h|h)
  · exact Or.inl ⟨h.1.1,fun hx ↦ h.2 ⟨hx,h.1.2⟩⟩
  · exact Or.inr ⟨h.1.1,fun hx ↦ h.2 ⟨hx,h.1.2⟩⟩

/-- Agreement on a countable dense family suffices because the first marginal
is fixed. Only the first space needs a separability hypothesis. -/
theorem sequence_match [IsSeparable μ] (hf : r.fst = μ) (hs : r.snd = ν)
    (hr : RectPositive r μ ν) :
    ∃ θ : ℕ → Measure (X × Y), (∀ n, θ n ≪ r ∧ (θ n).fst = μ ∧ (θ n).snd = ν) ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ (θ n).real (A ×ˢ B)) atTop (𝓝 ((μ.prod ν).real (A ×ˢ B))) := by
  classical
  obtain ⟨𝒜,hc,hd⟩ := exists_countable_measureDense μ
  obtain ⟨D,hD⟩ := hc.exists_eq_range hd.nonempty
  have hm (i : ℕ) := hd.measurable (D i) (hD.symm ▸ mem_range_self i)
  let s (n : ℕ) := (Finset.range n).image D
  have hs' (n : ℕ) : ∀ E ∈ s n, MeasurableSet E := by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact hm i
  choose θ ha h₁ h₂ hrect using fun n ↦ finite_match hf hs hr (s n) (hs' n)
    (Measure.AbsolutelyContinuous.rfl (μ := μ))
  refine ⟨θ,fun n ↦ ⟨ha n,h₁ n,by simpa using h₂ n⟩,?_⟩
  intro A B hA hB
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C,hC,hδ⟩ := hd.approx A hA (measure_ne_top μ A) (ε / 2) (half_pos hε)
  rw [hD] at hC
  obtain ⟨i,rfl⟩ := hC
  refine ⟨i + 1, fun n hn ↦ ?_⟩
  have he : (θ n).real (D i ×ˢ B) = (μ.prod ν).real (D i ×ˢ B) := by
    rw [Measure.real_def, Measure.real_def, Measure.prod_prod]
    rw [hrect n (D i) (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,rfl⟩) B hB]
  refine (dist_triangle _ ((θ n).real (D i ×ˢ B)) _).trans_lt ?_
  have hle : dist ((θ n).real (D i ×ˢ B)) ((μ.prod ν).real (A ×ˢ B)) ≤ μ.real (A ∆ D i) := by
    rw [he, dist_comm]
    exact close_rect Measure.fst_prod hA (hm i) hB
  refine (add_le_add (close_rect (h₁ n) hA (hm i) hB) hle).trans_lt ?_
  have ht : μ.real (A ∆ D i) < ε / 2 := ENNReal.toReal_lt_of_lt_ofReal hδ
  linarith

end LightMixing.Packing

namespace LightMixing
open Packing

/-- Lemma 2.6. The functions take values in the extended nonnegative reals.
They have integral one, are finite almost everywhere, and give integrable
real representatives. Both marginals are exact at every finite stage. -/
theorem lemma2_6 {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {r : Measure (Z × Z)}
    (hf : r.fst = ν) (hs : r.snd = ν) (hr : RectPositive r ν ν) :
    ∃ (h : ℕ → Z × Z → ℝ≥0∞) (θ : ℕ → Measure (Z × Z)),
      (∀ n, Measurable (h n) ∧ (∀ᵐ z ∂r, h n z < ⊤) ∧ (∫⁻ z, h n z ∂r) = 1 ∧
        Integrable (fun z ↦ (h n z).toReal) r ∧ r.withDensity (h n) = θ n ∧
        (θ n).fst = ν ∧ (θ n).snd = ν) ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ (θ n).real (A ×ˢ B)) atTop (𝓝 ((ν.prod ν).real (A ×ˢ B))) := by
  obtain ⟨θ,hθ,hl⟩ := sequence_match hf hs hr
  have := prob_of_fst hf
  refine ⟨fun n ↦ (θ n).rnDeriv r,θ,?_,hl⟩
  intro n
  obtain ⟨ha,hf',hs'⟩ := hθ n
  have := prob_of_fst hf'
  have h1 : (∫⁻ z, (θ n).rnDeriv r z ∂r) = 1 :=
    (Measure.lintegral_rnDeriv ha).trans measure_univ
  exact ⟨Measure.measurable_rnDeriv _ _,Measure.rnDeriv_lt_top _ _,h1,
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (by rw [h1]; exact ENNReal.one_ne_top),
    Measure.withDensity_rnDeriv_eq _ _ ha,hf',hs'⟩

end LightMixing
end
end
