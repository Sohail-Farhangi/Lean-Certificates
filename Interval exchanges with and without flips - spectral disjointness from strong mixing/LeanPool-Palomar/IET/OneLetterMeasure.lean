module

public import IET.OneLetter
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Common partial returns for Koopman operators -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace IET.OneLetter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
  {E : Set X}

/-- Restriction to a measurable set, viewed as an operator on the original space. -/
def cutFn (hE : MeasurableSet E) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp _

theorem cutFn_ae (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    cutFn hE f =ᵐ[μ] E.indicator f := MemLp.coeFn_toLp _

theorem norm_cutFn_le (hE : MeasurableSet E) (f : Lp ℂ 2 μ) : ‖cutFn hE f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutFn_ae hE f] with x hx
  by_cases he : x ∈ E <;> simp [hx, he]

/-- Multiplication by a characteristic function. -/
def cut (μ : Measure X) (hE : MeasurableSet E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := cutFn hE
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [cutFn_ae hE (f + g), Lp.coeFn_add f g, cutFn_ae hE f,
          cutFn_ae hE g, Lp.coeFn_add (cutFn hE f) (cutFn hE g)] with x ha hb hc hd he
        rw [ha, he, Pi.add_apply, hc, hd]
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, hb, Pi.add_apply]
        · simp [hx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [cutFn_ae hE (c • f), Lp.coeFn_smul c f, cutFn_ae hE f,
          Lp.coeFn_smul c (cutFn hE f)] with x ha hb hc hd
        by_cases hx : x ∈ E <;> simp [ha, hb, hc, hd, hx] }
    1 fun f => by simpa using norm_cutFn_le hE f

theorem iterates_ae (hT : MeasurePreserving T μ μ) (k : ℕ) (f : Lp ℂ 2 μ) :
    ((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ k) f) =ᵐ[μ] f ∘ T^[k] := by
  induction k with
  | zero => exact ae_eq_refl _
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ]
    exact (Lp.coeFn_compMeasurePreserving ((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ k) f) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp ih)

variable [IsFiniteMeasure μ]

/-- A countable union of measurable sets on which a moving piece has
asymptotically vanishing mass also has this property. -/
theorem vanishing_iUnion {A : ℕ → Set X} (S : ℕ → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hz : ∀ i, Tendsto (fun n => μ.real (A n ∩ S i)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (A n ∩ ⋃ i, S i)) atTop (𝓝 0) := by
  let D (k : ℕ) := (⋃ i, S i) \ ⋃ i ∈ Finset.range k, S i
  have hD : ∀ k, MeasurableSet (D k) := by
    intro k
    exact (MeasurableSet.iUnion hS).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun i _ => hS i)
  have hmono : Antitone D := by
    intro k l hkl
    exact sdiff_subset_sdiff_right (biUnion_subset_biUnion_left (Finset.range_mono hkl))
  have hempty : (⋂ k, D k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
    exact (mem_iInter.mp hx (i+1)).2
      (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), hi⟩)
  have ht : Tendsto (fun k => μ.real (D k)) atTop (𝓝 0) := by
    have ht₀ := tendsto_measure_iInter_atTop (fun k => (hD k).nullMeasurableSet) hmono
      ⟨0, measure_ne_top μ _⟩
    rw [hempty, measure_empty] at ht₀
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have hs : Tendsto (fun n => ∑ i ∈ Finset.range k, μ.real (A n ∩ S i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range k) (fun i _ => hz i)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  have hsub : A n ∩ (⋃ i, S i) ⊆ (⋃ i ∈ Finset.range k, A n ∩ S i) ∪ D k := by
    intro x hx
    by_cases h : x ∈ ⋃ i ∈ Finset.range k, S i
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
      exact Or.inl (mem_iUnion₂.mpr ⟨i, hi, hx.1, hxi⟩)
    · exact Or.inr ⟨hx.2, h⟩
  refine (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  exact ((add_lt_add ((measureReal_biUnion_finset_le _ _).trans_lt hn) hk).trans_eq
    (add_halves ε))

/-- Restriction norms tending to zero force the moving set to avoid the
support of every representative of the vector. -/
theorem vanishing_support {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    {f : Lp ℂ 2 μ} (hz : Tendsto (fun n => ‖cut μ (hA n) f‖) atTop (𝓝 0))
    {g : X → ℂ} (hg : Measurable g) (he : f =ᵐ[μ] g) :
    Tendsto (fun n => μ.real (A n ∩ Function.support g)) atTop (𝓝 0) := by
  let S (i : ℕ) := {x | 1 / ((i : ℝ) + 1) < ‖g x‖}
  have hS : ∀ i, MeasurableSet (S i) := fun i => measurableSet_lt measurable_const hg.norm
  have hsup : Function.support g = ⋃ i, S i := by
    ext x
    rw [Function.mem_support, mem_iUnion]
    constructor
    · exact fun h => exists_nat_one_div_lt (norm_pos_iff.mpr h)
    · rintro ⟨i, hi⟩
      exact norm_pos_iff.mp (lt_trans (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1)) hi)
  rw [hsup]
  apply vanishing_iUnion _ hS
  intro i
  have hub : Tendsto (fun n => (((i : ℝ) + 1) * ‖cut μ (hA n) f‖) ^ 2) atTop (𝓝 0) := by
    simpa using (hz.const_mul ((i : ℝ) + 1)).pow 2
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hub
  let B := A n ∩ S i
  have hB : MeasurableSet B := (hA n).inter (hS i)
  let v := indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℝ)
  have hnorm : ‖v‖ ^ 2 = μ.real B := by
    rw [← real_inner_self_eq_norm_sq]
    exact (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hB hB (measure_ne_top μ _)
      (measure_ne_top μ _)).trans (by rw [inter_self])
  rw [← hnorm]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hv : v =ᵐ[μ] B.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hw : cut μ (hA n) f =ᵐ[μ] (A n).indicator f := cutFn_ae (hA n) f
  filter_upwards [hv, hw, he] with x hx hy hfg
  by_cases hb : x ∈ B
  · rw [hx, indicator_of_mem hb, norm_one, hy, indicator_of_mem hb.1, hfg, mul_comm]
    exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < i + 1)).mp hb.2).le
  · rw [hx, indicator_of_notMem hb, norm_zero]
    positivity

/-- Ergodicity lets us use *all* the translates of the vector, instead of
first proving that the sets are asymptotically invariant. -/
theorem ergodic_obstruction (hT : Ergodic T μ)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (hpos : ¬ Tendsto (fun n => μ.real (A n)) atTop (𝓝 0))
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (hr : ∀ (g : Lp ℂ 2 μ) (i : ℕ), Tendsto (fun n =>
      cut μ (hA n) ((Lp.compMeasurePreservingₗᵢ ℂ T hT.toMeasurePreserving ^ (i * h n)) g - g))
      atTop (𝓝 0))
    (f : Lp ℂ 2 μ)
    (hf : Tendsto (fun n : ℕ => ⟪f, (Lp.compMeasurePreservingₗᵢ ℂ T hT.toMeasurePreserving ^ n) f⟫_ℂ)
      atTop (𝓝 0)) : f = 0 := by
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT.toMeasurePreserving
  let S (i : ℕ) := Function.support (f ∘ T^[i])
  have hm (i : ℕ) : Measurable (f ∘ T^[i]) :=
    (Lp.stronglyMeasurable f).measurable.comp (hT.measurable.iterate i)
  have hS : ∀ i, MeasurableSet (S i) := fun i => measurableSet_support (hm i)
  have hinv : T ⁻¹' (⋃ i, S i) ≤ᵐ[μ] ⋃ i, S i := by
    apply Eventually.of_forall
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show T x ∈ ⋃ i, S i from hx)
    exact mem_iUnion.mpr ⟨i+1, hi⟩
  rcases hT.ae_empty_or_univ_of_preimage_ae_le
      (MeasurableSet.iUnion hS).nullMeasurableSet hinv with hempty | hall
  · apply Lp.ext
    filter_upwards [hempty, Lp.coeFn_zero ℂ 2 μ] with x hx hz
    rw [hz, Pi.zero_apply]
    by_contra hne
    have hx' : x ∈ ⋃ i, S i := mem_iUnion.mpr ⟨0, hne⟩
    exact (show x ∉ (∅ : Set X) from notMem_empty _) (hx ▸ hx')
  · exfalso
    apply hpos
    have hzero (i : ℕ) : Tendsto (fun n => μ.real (A n ∩ S i)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ => ⟪(U ^ i) f, (U ^ n) ((U ^ i) f)⟫_ℂ)
          atTop (𝓝 0) := by
        refine hf.congr' (Eventually.of_forall fun n => ?_)
        have heq : (U ^ n) ((U ^ i) f) = (U ^ i) ((U ^ n) f) := by
          change ((U ^ n) * (U ^ i)) f = ((U ^ i) * (U ^ n)) f
          rw [← pow_add, ← pow_add, Nat.add_comm]
        change ⟪f, (U ^ n) f⟫_ℂ = ⟪(U ^ i) f, (U ^ n) ((U ^ i) f)⟫_ℂ
        rw [heq, LinearIsometry.inner_map_map]
      exact vanishing_support hA (mass_tendsto_zero hshift hh (fun n => cut μ (hA n))
        (fun n g => norm_cutFn_le (hA n) g) (hr _)) (hm i)
        (iterates_ae hT.toMeasurePreserving i f)
    refine (vanishing_iUnion S hS hzero).congr' (Eventually.of_forall fun n => ?_)
    exact congrArg ENNReal.toReal (measure_congr (show A n ∩ (⋃ i, S i) =ᵐ[μ] A n by
      filter_upwards [hall] with x hx
      change (x ∈ ⋃ i, S i) = (x ∈ univ) at hx
      change (x ∈ A n ∧ x ∈ ⋃ i, S i) = (x ∈ A n)
      rw [hx]
      simp))

end IET.OneLetter
end
