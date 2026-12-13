module
public import Szemeredi.GraphFirstWeak

/-! # The first insertion with its projection, reference pair and witness -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace

namespace Szemeredi.Graph.Suffix.First

open Szemeredi.Backward Szemeredi.Graph.Replicas

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
attribute [local instance] Ultrafilter.semigroup

variable {a k : ℕ} {μ : ProbabilityMeasure (ShiftSpace k)}
  {p : Ultrafilter Gamma}

abbrev level (hi : ShiftInvariant μ) (a : ℕ) := (initial hi (a+1)).trim

/-- Existence from just shift invariance and idempotence. The same entry
of the induction supplies the label, the conditional sampler and both laws. -/
theorem first_step (hi : ShiftInvariant μ) (hp : p*p = p) (a : ℕ) :
    ∃ (S : Selected (basic μ) a p) (α β : ProbabilityMeasure (space 1 (ShiftSpace k)))
        (R : Entry (level hi a) S α β),
      let ℓ := S.label (level hi a) ∘ start
      let labelLaw := (μ : Measure (ShiftSpace k)).map ℓ
      let draw := R.sample.draw
      let P := Q (μ := (μ : Measure (ShiftSpace k)))
        ((S.measurable (level hi a)).comp start_meas).comap_le
      (∀ u v : Hilb μ,
        Tendsto (fun g => ⟪u,Backward.U (hi (axis k a g)) v⟫) (p : Filter Gamma)
          (𝓝 ⟪u,P v⟫)) ∧
      (∀ u : Hilb μ, (∃ v, P v = u) ↔
        AEStronglyMeasurable[MeasurableSpace.comap ℓ inferInstance]
          u (μ : Measure (ShiftSpace k))) ∧
      (μ : Measure (ShiftSpace k)).map (fun x => (ℓ x,x)) =
        (labelLaw.prod Rejoin.V).map (fun z => (z.1,draw z)) ∧
      (R.ref : Measure (Entry.film 1 k (ShiftSpace k))).map (rows (level hi a)) =
        (labelLaw.prod (Rejoin.V.prod Rejoin.V)).map
          (fun z => (draw (z.1,z.2.2),draw (z.1,z.2.1))) ∧
      (Entry.wit (level hi a) β : Measure (Entry.film 1 k (ShiftSpace k))).map
        (rows (level hi a)) = (μ : Measure (ShiftSpace k)).map (fun x => (x,x)) := by
  obtain ⟨S⟩ := select hp ((initial hi (a+1)).prepend (first_valid μ p (a+1)))
  obtain ⟨α,β,hgrid⟩ := Seeds.Grid.exists_gridLaw (basic_hierarchy μ)
  obtain ⟨R⟩ := make_entry (level hi a) S one_pos hgrid
  refine ⟨S,α,β,R,weak_last (level hi a) S hi,range_iff (level hi a) S,?_,?_,diagonal_pair R⟩
  · have h := sample_label R
    have hm := (S.measurable (level hi a)).prodMk (level hi a).diagonal.mp.measurable
    rw [show ((basic μ).ref : Measure (Point k)) = (μ : Measure _).map start from rfl,
      Measure.map_map hm start_meas, Measure.map_map (S.measurable (level hi a)) start_meas] at h
    exact h
  · have h := independent_pair R
    rw [show ((basic μ).ref : Measure (Point k)) = (μ : Measure _).map start from rfl,
      Measure.map_map (S.measurable (level hi a)) start_meas] at h
    exact h

end Szemeredi.Graph.Suffix.First
