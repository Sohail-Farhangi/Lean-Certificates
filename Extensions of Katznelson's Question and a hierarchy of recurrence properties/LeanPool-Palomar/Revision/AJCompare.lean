module
public import Revision.AJLinks

/-! The B-averages converge in norm to the pullback of the ordinary polynomial limit at coordinate zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining

theorem Linked.difference {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {x y : ℤ → E} {u v : G}
    (h : Linked x u x u) (h' : Linked x u y v) (hy : Linked y v y v) :
    Linked (fun n => x n - y n) (u-v) (fun n => x n - y n) (u-v) :=
  (h.sub h'.symm).symm.sub (h'.sub hy).symm

variable {Z : Process} {J : Law Z}
open Weight

theorem compare (h : Moments J) (w : Word Z) (α : Weight)
    {δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ n, dist (α.avg (fun k => w.x (n+k))) (α.avg w.x) ≤ δ) :
    dist (α.avg (fun k => J.U (b k) (J.cyl w).vec)) (J.copy 0 (α.avg w.x)) ≤ δ := by
  have hh := (link_both h w α).difference (link_shifted h w α) (link_copy J _)
  rw [dist_eq_norm]
  exact hh.bound hd (fun n => by rw [← dist_eq_norm]; exact ha n)

theorem ordinary (h : Moments J) (w : Word Z) {L : Space Z} (ho : Ordinary w.x L) :
    Tendsto (fun m => (block m).avg (fun k => J.U (b k) (J.cyl w).vec)) atTop
      (𝓝 (J.copy 0 L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < ε/4 := by positivity
  filter_upwards [ho (ε/4) hd] with m hm
  have ht : dist ((block m).avg w.x) L ≤ ε/4 := by simpa using hm 0
  have hb := compare h w (block m) (δ:=ε/2) (by positivity) (fun n => by
    exact (dist_triangle_right _ _ L).trans (by linarith [hm n]))
  exact (dist_triangle _ (J.copy 0 ((block m).avg w.x)) _).trans_lt
    (by rw [(J.copy 0).dist_map]; linarith)

end Joining

end Katznelson.Lifting.Averaging
end
