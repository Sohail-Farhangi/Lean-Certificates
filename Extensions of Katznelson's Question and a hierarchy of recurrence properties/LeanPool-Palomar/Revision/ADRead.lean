module
public import Revision.ADTrial

/-! Continuous readouts preserve simultaneous approximation and recover their targets by uniqueness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace Degree
open Weight
variable {V : Times} {ι : Type} [Fintype ι]

theorem read_value {t : Trial V} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℤ → G} {y : G} (hr : Read t.x f)
    (hy : Tendsto (fun k => (block k).avg f) atTop (𝓝 y)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : Weight, dist (α.avg t.x) t.L < δ → dist (α.avg f) y < ε := by
  obtain ⟨φ,h⟩ := hr
  have hl : Tendsto (fun k => (block k).avg f) atTop (𝓝 (φ t.L)) := by
    simp_rw [Read.avg φ h]
    exact (φ.continuous.tendsto _).comp t.ordinary.tendsto
  rw [tendsto_nhds_unique hy hl]
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x:=t.L)) ε he
  exact ⟨δ,hd,fun α ha => by rw [Read.avg φ h]; exact hδ ha⟩

theorem Win.reads {t : ι → Trial V} (hw : Win t)
    {G : ι → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    {f : ∀ i, ℤ → G i} {y : ∀ i, G i}
    (hr : ∀ i, Read (t i).x (f i))
    (hy : ∀ i, Tendsto (fun k => (block k).avg (f i)) atTop (𝓝 (y i))) :
    Matched f y V := by
  intro r ε he
  obtain ⟨δ,hd,hδ⟩ := finite_tolerance
    (P:=fun i d => ∀ α : Weight, dist (α.avg (t i).x) (t i).L < d → dist (α.avg (f i)) (y i) < ε)
    (fun i => read_value (hr i) (hy i) he)
    (fun _ _ _ hab hb α ha => hb α (ha.trans_le hab))
  obtain ⟨α,ha,h⟩ := hw r δ hd
  exact ⟨α,ha,fun i => hδ i α (h i)⟩

end Degree

end Katznelson.Lifting.Averaging
end
