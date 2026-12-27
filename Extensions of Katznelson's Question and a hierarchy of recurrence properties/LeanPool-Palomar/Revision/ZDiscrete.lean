module
public import Revision.ZState

/-! Distinct commuting idempotents are norm separated, independently of their ranks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem close {A B : E →L[ℝ] E}
    (hA : ∀ x, A (A x) = A x) (hB : ∀ x, B (B x) = B x)
    (hc : ∀ x, A (B x) = B (A x)) (hd : dist A B < 1) (x : E) : B (A x) = A x := by
  let u := A x - B (A x)
  have he : (A-B) u = u := by
    simp [u,hA,hB,hc]
  by_contra h
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  rw [dist_eq_norm] at hd
  have hj := ((A-B).le_opNorm u).trans_lt (mul_lt_mul_of_pos_right hd hu)
  rw [he,one_mul] at hj
  exact (lt_irrefl _) hj

theorem discrete_family {X : Type} [MetricSpace X] {S : Set X} (h : TotallyBounded S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y < 1 → x = y) : S.Finite := by
  obtain ⟨U,hu,hs⟩ := Metric.totallyBounded_iff.mp h (1/2) (by norm_num)
  have ht (c : X) : (S ∩ Metric.ball c (1/2)).Subsingleton := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    exact hd _ hx _ hy ((dist_triangle_right _ _ c).trans_lt
      (by linarith [Metric.mem_ball.mp hx', Metric.mem_ball.mp hy']))
  apply (hu.biUnion (fun c _ => (ht c).finite)).subset
  intro x hx
  obtain ⟨c,hc,hh⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Set.mem_iUnion₂.mpr ⟨c,hc,hx,hh⟩

end Katznelson.Lifting.Averaging.ZeroMean
end
