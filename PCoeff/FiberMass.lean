module

public import PCoeff.Cloud
public import PCoeff.Tail
public import PCoeff.Regenerate

/-! # Upper probabilities from single-word weights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type*} [Fintype ι] {P : Law ι} {G : Gauge α} {y : ι → Space d}
  {B A L p δ V : ℝ} {j n q : ℕ}


theorem Law.image_bound [DecidableEq α] (P : Law ι) (f : ι → α) (s : Set ι) :
    P.prob s ≤ ∑ w ∈ (Finset.univ.filter (· ∈ s)).image f, P.prob {i | f i = w} := by
  let R := (Finset.univ.filter (· ∈ s)).image f
  unfold prob avg
  change _ ≤ ∑ w ∈ R, _
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hn : ∀ w ∈ R, 0 ≤ P.w i * Set.indicator {i | f i = w} (fun _ ↦ (1:ℝ)) i :=
    fun _ _ ↦ mul_nonneg (P.nn _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  by_cases hi : i ∈ s
  · have hr : f i ∈ R := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    refine le_trans ?_ (Finset.single_le_sum hn hr)
    simp [hi]
  simp only [Set.indicator_of_notMem hi,mul_zero]
  exact Finset.sum_nonneg hn

theorem Law.fiber_bound (f : ι → Word α q) (hp : p ∈ Icc G.a G.b)
    (hB : 0 ≤ B) (h : ∀ w, P.prob {i | f i = w} ≤ B * G.wt p w) (s : Set ι) :
    P.prob s ≤ B * G.mass (f '' s) p := by
  refine (P.image_bound f s).trans ?_
  have hs := G.sums hp (f '' s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum
    ((Finset.univ.filter (· ∈ s)).image f) (fun _ _ ↦ G.term_nn _ _ _)) hB)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  have he : f i ∈ f '' s := ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩
  rw [Gauge.term,Set.indicator_of_mem he]
  exact h _

end Radial

end PMix.Fixed
