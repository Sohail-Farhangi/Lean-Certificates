module
public import Revision.Group
public import Revision.Visiting

/-! Approximate visits can be taken along integer iterates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [hd : Fact (Drive.Distal T)] {L : Subgroup (E T)} [CompactSpace L]

def together (L : Subgroup (E T)) (y : X) (ε : ℝ) :=
  {p : L | ∃ n : ℤ, dist (T n y) y < ε ∧ dist (T n (p.val.val y)) y < ε}

omit [CompactSpace L] in
theorem together_open (y : X) (ε : ℝ) : IsOpen (together L y ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨n,hn,hx⟩
  have hc : Continuous fun p : L => T n (p.val.val y) :=
    (T.cont n).comp ((continuous_apply y).comp ((em T).continuous.comp continuous_subtype_val))
  exact Filter.mem_of_superset ((Metric.isOpen_ball.preimage hc).mem_nhds hx)
    (fun q h => ⟨n,hn,h⟩)

theorem together_dense (ht : ∀ x : shadow L, Touch 1 x)
    (y : X) {ε : ℝ} (he : 0 < ε) : Dense (together L y ε) := by
  let U := {p : E T | dist (p.val y) y < ε}
  have hu : IsOpen U := Metric.isOpen_ball.preimage ((continuous_apply y).comp (em T).continuous)
  refine (visit_dense ht hu ⟨1,by change dist y y < ε; rwa [dist_self]⟩).mono ?_
  rintro p ⟨q,hq,hp⟩
  obtain ⟨n,hn⟩ := (dense_step T).exists_mem_open
    (hu.inter (hu.preimage (right T p.val))) ⟨q,hq,hp⟩
  exact ⟨n,hn⟩

end Katznelson.Hull
end
