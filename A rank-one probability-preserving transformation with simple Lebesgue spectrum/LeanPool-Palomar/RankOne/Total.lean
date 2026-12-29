module

public import RankOne.Bases

/-!
# Totality on the probability space

A function orthogonal to all translated differences has the same
integral on every level of a given tower. The absolute integral over a
union of levels is then bounded by the absolute integral over the whole
tower. Approximate the chosen set and the whole space simultaneously.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- Orthogonality to successive differences means that the integral is
the same on every level of a given tower. -/
lemma constant_levels {g : Hilb S.μ}
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0) (s i : ℕ) :
    ⟪S.ledge s i,g⟫_ℂ = ⟪S.ledge s 0,g⟫_ℂ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hg s i
    rw [delta,map_sub,← U_add,U_vec,U_vec,inner_sub_left,inner_smul_left,inner_smul_left,
      sub_eq_zero] at h
    have hn : conj (S.scale s) ≠ 0 := by simpa using S.scale_ne s
    rw [Nat.cast_succ,← mul_left_cancel₀ hn h,ih]

lemma selected_le {g : Hilb S.μ}
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0)
    (s : ℕ) (J : Finset (Fin (R.h s))) :
    ‖⟪ind S.μ (R.selected_meas s J),g⟫_ℂ‖ ≤ ‖⟪ind S.μ (R.tower_meas s),g⟫_ℂ‖ := by
  rw [S.ledge_sum,S.ledge_all,sum_inner,sum_inner]
  simp only [S.constant_levels hg,Finset.sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast J.card_le_univ) (norm_nonneg _)

/-- A selected union and the full tower approximate a given set and
the whole space at the same time. -/
lemma annihilates {g : Hilb S.μ} (hm : g ∈ meanZero S.μ)
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0)
    {D : Set X} (hd : MeasurableSet D) {δ : ℝ} (hp : 0 < δ) :
    ‖⟪ind S.μ hd,g⟫_ℂ‖ ≤ δ*‖g‖ + δ*‖g‖ := by
  have hpos := pow_pos hp 2
  obtain ⟨s,⟨J,hJ⟩,hs⟩ := ((S.approximate hd hpos).and
    (rate_zero.eventually (gt_mem_nhds hpos))).exists
  let V := ind S.μ (R.selected_meas s J)
  let W := ind S.μ (R.tower_meas s)
  have h1 : ‖ind S.μ hd - V‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
    unfold V
    rw [ind_dist]
    exact hJ.le
  have h2 : ‖W - ones S.μ‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
    change ‖ind S.μ (R.tower_meas s) - ind S.μ MeasurableSet.univ‖^2 ≤ _
    rw [ind_dist,show R.tower s ∆ univ = (R.tower s)ᶜ by ext x; simp [mem_symmDiff]]
    exact (S.uncovered s).trans hs.le
  have h3 : ‖⟪W,g⟫_ℂ‖ ≤ δ*‖g‖ := by
    have he : ⟪W,g⟫_ℂ = ⟪W - ones S.μ,g⟫_ℂ := by
      rw [inner_sub_left,(mem_zero _ _).mp hm,sub_zero]
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  calc
    _ = ‖⟪ind S.μ hd - V,g⟫_ℂ + ⟪V,g⟫_ℂ‖ := by rw [inner_sub_left,sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      ((S.selected_le hg s J).trans h3))

theorem total {g : Hilb S.μ} (hm : g ∈ meanZero S.μ)
    (hg : ∀ s k, ⟪S.U k (S.delta s),g⟫_ℂ = 0) : g = 0 := by
  apply indicators_total
  intro D hd
  apply norm_le_zero_iff.mp
  have h := rate_zero.mul_const ‖g‖
  have ht : Tendsto (fun n ↦ rate n * ‖g‖ + rate n * ‖g‖) atTop (𝓝 0) := by
    simpa using h.add h
  exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ S.annihilates hm hg hd (rate_pos n))

theorem family_dense :
    (Submodule.span ℂ (Set.range (fun p : ℕ × ℤ ↦ S.family p.1 p.2))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro g hg
  change g = 0
  apply Subtype.ext
  apply S.total g.property
  intro s k
  exact (Submodule.mem_orthogonal _ _).mp hg (S.family s k)
    (Submodule.subset_span ⟨(s,k),rfl⟩)

end Recipe.Realization
end RankOne
