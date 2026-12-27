module
public import Revision.AMin

/-! A common asymptotic center in decreasing convex sets; no weak compactness hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem center (C : ℕ → Set E) (hc : ∀ i, IsClosed (C i)) (hv : ∀ i, Convex ℝ (C i))
    (ha : Antitone C) (hn : ∀ i, (C i).Nonempty) (L : ℝ)
    (hb : ∀ i, ∃ x ∈ C i, ‖x‖^2 ≤ L) : ∃ x, (∀ i, x ∈ C i) ∧
      ∀ u : ℕ → E, (∀ i, u (i+1) ∈ C i) → (∀ i, ‖u i‖ = ‖x‖) → Tendsto u atTop (𝓝 x) := by
  choose y hy hmin using fun i => bottom (hc i) (hv i) (hn i)
  let a := fun i => ‖y i‖ ^ 2
  have hm : Monotone a := fun i j hij => hmin i _ (ha hij (hy j))
  have hu : BddAbove (Set.range a) := by
    refine ⟨L,Set.forall_mem_range.mpr fun i => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hb i
    exact (hmin i x hx).trans hx'
  let b := ⨆ i, a i
  have hi (i : ℕ) : ‖y i‖^2 ≤ b := le_ciSup hu i
  have ht : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciSup hm hu
  let δ (n) := Real.sqrt (4*(b-a n))
  have hz : Tendsto δ atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,Real.sqrt_zero] using
      (((tendsto_const_nhds (x:=(4:ℝ))).mul ((tendsto_const_nhds (x:=b)).sub ht)).sqrt)
  have hcy : CauchySeq y := cauchySeq_iff_le_tendsto_0.mpr ⟨δ,fun _ => Real.sqrt_nonneg _,
    fun j k i hj hk => diameter (hv i) (hmin i) (ha hj (hy j)) (ha hk (hy k)) (hi j) (hi k),hz⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hcy
  have hx' (i) : x ∈ C i := (hc i).mem_of_tendsto hx
    ((eventually_ge_atTop i).mono fun j ij => ha ij (hy j))
  have he : ‖x‖ ^ 2 = b := tendsto_nhds_unique (hx.norm.pow 2) ht
  refine ⟨x,hx',fun u h h' => ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1,tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => dist_nonneg) (fun i => diameter (hv i) (hmin i) (h i) (hx' i)
      (by rw [h',he]) he.le)

end Katznelson.Lifting.Averaging
end
