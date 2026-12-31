module

public import PCoeff.ScorePower

/-! # A finite score certifies the actual measurable covering test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

namespace Score
variable {D : Finset (List (Fin k))}


theorem covers (hr : r.Valid) (hx : ∀ i, 0 < x i) (h : ∀ u ∈ D, same r u w) :
    Covers r x D w (parts r D x) := by
  refine ⟨fun i t ht ↦ ?_,fun i ↦ D.measurableSet_biUnion
    (fun _ _ ↦ measurableSet_Ico),fun i t ht ↦ ?_⟩
  · obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp ht
    exact ((mem_strip hr hx).mp hu).1
  obtain ⟨u,hu,ht⟩ := mem_iUnion₂.mp ht
  exact ⟨u,hu,h u hu,((mem_strip hr hx).mp ht).2⟩

theorem aligned (hr : Standard r) (hx : ∀ i, 0 < x i) (h : Fits r D)
    (he : a * (z ⬝ᵥ x) ≤ power r D x z) : Aligned r x z D a := by
  have hu := union_size hr hx h
  obtain ⟨w,hw,hne,hh⟩ := h
  refine ⟨w,hw,hne,parts r D x,covers hr.1 hx hh,?_⟩
  rw [hu]
  exact he

theorem aligned_scale (hr : Standard r) (hx : ∀ i, 0 < x i) (h : Fits r D)
    (he : a * (z ⬝ᵥ x) ≤ power r D x z) (ht : 0 < t) :
    Aligned r (t • x) z D a := by
  refine aligned hr (fun i ↦ mul_pos ht (hx i)) h ?_
  rw [power_scale ht,dotProduct_smul,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he ht.le

end Score

end Clock

end PMix.Fixed
