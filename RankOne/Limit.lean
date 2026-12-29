module

public import RankOne.Average

/-!
# Pass all finite cutting rules to a single probability measure

The fraction of the period covered by tower s is at least 1 − 2⁻ˢ,
uniformly in the final stage. Compactness gives a limit along an
ultrafilter extending the tails. The clopen constraints and shift
invariance pass to this limit.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

lemma base_lt (s : ℕ) (i : Fin (R.N s)) : R.base s i < R.h (s+1) := by
  have := R.pad s i; omega

lemma base_inj (s : ℕ) : Function.Injective (R.base s) := by
  intro i j h
  by_contra hij
  have := R.hpos s
  rcases R.sep s i j hij with h|h <;> omega

lemma split_width {μ : Measure X} [IsProbabilityMeasure μ] {s : ℕ}
    (hp : ∀ k, MeasurePreserving (shift k) μ μ)
    (hs : ∀ᵐ x ∂μ, x ∈ R.separated (s+1)) (hc : ∀ᵐ x ∂μ, x ∈ R.copied s) :
    μ.real (mark s 0) = (R.N s : ℝ)*μ.real (mark (s+1) 0) := by
  have h := R.count_marks hp hs (R.base s) (R.base_inj s) (R.base_lt s)
  rw [Fintype.card_fin] at h
  rw [← h]
  apply measureReal_congr
  filter_upwards [hc] with x hx
  exact propext (hx.trans mem_iUnion.symm)

lemma large_periodic {s t : ℕ} (hs : s ≤ t) :
    1-rate s ≤ (R.h s:ℝ)*(R.periodic t : Measure X).real (mark s 0) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    have h := R.count_marks (R.periodic_pres t) (R.periodic_sep (le_refl t))
      Fin.val Fin.val_injective (fun i : Fin (R.h t) ↦ i.isLt)
    have hu : (⋃ i : Fin (R.h t), mark t i.val) =ᵐ[(R.periodic t : Measure X)] univ := by
      apply average_ae (f:=R.word t)
      intro u
      exact propext ⟨fun _ ↦ trivial,fun _ ↦ mem_iUnion.mpr (R.full_word t u)⟩
    rw [Fintype.card_fin,measureReal_congr hu,measureReal_def,measure_univ,
      ENNReal.toReal_one] at h
    rw [← h]
    exact sub_le_self _ (rate_pos _).le
  | of_succ s hs ih =>
    let μ := (R.periodic t : Measure X)
    rw [R.split_width (R.periodic_pres t) (R.periodic_sep hs) (R.periodic_copy hs),
      ← mul_assoc,mul_comm (R.h s:ℝ)]
    have hp : 0 ≤ 1-rate (s+1) := sub_nonneg.mpr (rate_le _)
    have h := mul_le_mul_of_nonneg_right (R.coverage s) (measureReal_nonneg (μ:=μ) (s:=mark (s+1) 0))
    rw [mul_assoc] at h
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih hp).trans h)
    rw [rate_succ]
    nlinarith [sq_nonneg (rate s)]

lemma limit_ae {F : Filter ℕ} [F.NeBot] (hle : F ≤ atTop)
    {p : ProbabilityMeasure X} (ht : Tendsto R.periodic F (𝓝 p))
    {D : Set X} (hD : IsClopen D)
    (h : ∀ᶠ t in atTop, ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ D) :
    ∀ᵐ x ∂(p:Measure X), x ∈ D := by
  have ht' := ((clopen_prob hD.compl).tendsto p).comp ht
  rw [ae_iff]
  change (p:Measure X) Dᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.filter_mono hle] with t ht
  exact ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp ht)).symm

/-- A cluster point keeps every finite-scale cutting rule. -/
theorem realize : Nonempty R.Realization := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hle : (F:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨p,_,hp⟩ := isCompact_univ.ultrafilter_le_nhds' (F.map R.periodic) univ_mem
  have ht : Tendsto R.periodic (F:Filter ℕ) (𝓝 p) := hp
  refine ⟨⟨p,inferInstance,?_,?_,?_,?_⟩⟩
  · intro k
    refine ⟨(shift_cont k).measurable,?_⟩
    have hk := ((ProbabilityMeasure.continuous_map (shift_cont k)).tendsto p).comp ht
    have e : p.map (shift k) = p := by
      refine tendsto_nhds_unique hk (ht.congr' ?_)
      exact Eventually.of_forall fun t ↦ Subtype.ext (R.periodic_pres t k).map_eq.symm
    exact congrArg ProbabilityMeasure.toMeasure e
  · intro s
    apply R.limit_ae hle ht (R.separated_clopen s)
    filter_upwards [eventually_ge_atTop s] with t ht
    exact R.periodic_sep ht
  · intro s
    apply R.limit_ae hle ht (R.copied_clopen s)
    filter_upwards [eventually_gt_atTop s] with t ht
    exact R.periodic_copy ht
  · intro s
    apply ge_of_tendsto ((((clopen_prob (mark_clopen s 0)).tendsto p).comp ht).const_mul _)
    filter_upwards [(eventually_ge_atTop s).filter_mono hle] with t ht
    exact R.large_periodic ht

end Recipe
end RankOne
