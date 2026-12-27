module
public import Revision.Intersection
public import Katznelson.SimpleTests

/-! Small arcs for measurable circle factors; iterate the eigenfunction equation on conull sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

theorem some_arc [IsProbabilityMeasure μ] {f : Y → Torus} (hf : Measurable f)
    {ε : ℝ} (he : 0 < ε) : ∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) < ε := by
  obtain ⟨s,hs⟩ := (isCompact_univ (X:=Torus)).elim_finite_subcover
    (fun a => Metric.ball a (ε/2)) (fun _ => Metric.isOpen_ball)
    (fun a _ => mem_iUnion.mpr ⟨a,Metric.mem_ball_self (half_pos he)⟩)
  have hh : ∃ a ∈ s, μ (f ⁻¹' Metric.ball a (ε/2)) ≠ 0 := by
    by_contra! h
    have hx : Set.univ ⊆ ⋃ a ∈ s, f ⁻¹' Metric.ball a (ε/2) := by
      intro x _
      obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ (f x)))
      exact mem_iUnion₂.mpr ⟨a,ha,hx⟩
    have := measure_mono_null hx (measure_biUnion_null_iff s.countable_toSet |>.mpr h)
    simp at this
  obtain ⟨a,_,ha⟩ := hh
  refine ⟨_,hf Metric.isOpen_ball.measurableSet,ha,fun x hx y hy => ?_⟩
  exact (dist_triangle_right _ _ a).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq (add_halves _))

theorem phase_iterate {S : Y → Y} (hs : MeasurePreserving S μ μ) {f : Y → Torus}
    {α : Torus} (h : ∀ᵐ x ∂μ, f (S x) = f x + α) (n : ℕ) :
    ∀ᵐ x ∂μ, f (S^[n] x) = f x + n • α := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(hs.iterate n).quasiMeasurePreserving.ae h] with x hx hx'
    rw [Function.iterate_succ_apply',hx',hx,add_assoc,succ_nsmul]

theorem Record.simple {X : Set Ω} (C : Record X) (j : ℕ) (α : Torus) :
    ∃ d ∈ C.D (j+1), ‖d • α‖ < err (j+1) := by
  obtain ⟨_,⟨d,hd,rfl⟩,hu⟩ := Tower.hit_simple (C.hits (j+1)) (fun _ => α)
  exact ⟨d,hd,by simpa using hu 0⟩

end Katznelson.ZeroCase
end
