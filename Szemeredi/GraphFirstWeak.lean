module
public import Szemeredi.GraphFirstPair
public import Szemeredi.MomentsTraceLift

/-! # Identification of the weak projection in Remark 4.11 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace

namespace Szemeredi.Graph.Suffix.First

open Szemeredi.Backward
open Szemeredi.Moments (pull_ae pull_ind collapse collapse_norm inner_collapse innerQ)
open Szemeredi.Moments.Trace (pull_comp lift_projection)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {k a : ℕ} {μ : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
  (L : Level (basic μ) μ a) (S : Selected (basic μ) a p)

theorem constant_mp (μ : ProbabilityMeasure (ShiftSpace k)) :
    MeasurePreserving start (μ : Measure (ShiftSpace k)) (μ.map start : Measure (Point k)) :=
  ⟨start_meas,rfl⟩

theorem pull_back (u : Hilb μ) :
    Moments.pull (constant_mp μ) (Moments.pull (start_mp μ (opposite 0)) u) = u := by
  rw [pull_comp]
  apply Lp.ext
  exact pull_ae _ _

theorem project_inner (u v : Hilb μ) :
    ⟪Moments.pull (start_mp μ (opposite 0)) u,S.ref.op (Moments.pull (start_mp μ (opposite 0)) v)⟫ =
    ⟪u,Q ((S.measurable L).comp start_meas).comap_le v⟫ := by
  rw [projection L S]
  change ⟪Moments.pull (start_mp μ (opposite 0)) u,
    Q (S.measurable L).comap_le (Moments.pull (start_mp μ (opposite 0)) v)⟫ = _
  rw [← (Moments.pull (constant_mp μ)).inner_map_map,← lift_projection (constant_mp μ) (S.measurable L),
    pull_back,pull_back]

/-- Compare actual shifts with the approximate action on the empty face.
The error is precisely the discrepancy event tested in admissibility. -/
theorem rectangle {A B : Set (ShiftSpace k)} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun g => (μ : Measure (ShiftSpace k)).real
      (A ∩ symShift (axis k a g) ⁻¹' B)) (p : Filter Gamma)
      (𝓝 ⟪mark μ ha,Q ((S.measurable L).comp start_meas).comap_le (mark μ hb)⟫) := by
  let P := production (basic μ) a
  let j : Face 1 := opposite 0
  have hj := start_mp μ j
  have ho : ∀ {C : Set (ShiftSpace k)} (hc : MeasurableSet C),
      Moments.pull (start_mp μ (opposite 0)) (mark μ hc) =
        mark P.ref (hc.preimage hj.measurable) := fun hc => pull_ind (hx := hj) hc
  rw [← project_inner, ho, ho]
  obtain ⟨ht,he,hr,_⟩ := Presentation.admissible_iff.mp S.ok
  have hv := (P.maps.proper P.href).rectangle hr (ha.preimage hj.measurable) (cylinder hb j)
  rw [← congrArg (fun q : Ultrafilter Gamma => (q : Filter Gamma)) ht,Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(he 0 B hb).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hv _ (half_pos hε)] with s hs hw
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_le
    (add_lt_add (lt_of_le_of_lt ?_ hs) hw) (add_halves ε).le)
  let U := A ∩ symShift (axis k a (P.time s)) ⁻¹' B
  let V := A ∩ P.maps.act s j ⁻¹' B
  let W := P.bad 0 B s
  have hm : MeasurableSet V := ha.inter (hb.preimage (P.maps.mp s j).measurable)
  have hu (x : ShiftSpace k) (hx : x ∉ W) : x ∈ U ↔ x ∈ V := by
    have he' : active k a 1 (P.time s) = axis k a (P.time s) := by
      rw [grow a 0, active_zero, one_mul]
    have h : P.maps.act s j x ∈ B ↔ symShift (active k a 1 (P.time s)) x ∈ B :=
      not_not.mp hx
    rw [he'] at h
    exact and_congr_right' h.symm
  have h₁ : U ⊆ V ∪ W := by
    intro x hx
    by_cases hh : x ∈ W
    · exact Or.inr hh
    · exact Or.inl ((hu x hh).mp hx)
  have h₂ : V ⊆ U ∪ W := by
    intro x hx
    by_cases hh : x ∈ W
    · exact Or.inr hh
    · exact Or.inl ((hu x hh).mpr hx)
  have h₃ := (measureReal_mono (μ := (μ : Measure (ShiftSpace k))) h₁).trans
    (measureReal_union_le _ _)
  have h₄ := (measureReal_mono (μ := (μ : Measure (ShiftSpace k))) h₂).trans
    (measureReal_union_le _ _)
  change dist ((μ : Measure _).real U)
    ((μ.map start : Measure (Point k)).real ((fun z => z j) ⁻¹' V)) ≤
      (μ : Measure _).real W
  rw [hj.measureReal_preimage hm.nullMeasurableSet, Real.dist_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The stationary label read on the original space generates exactly the
conditional expectation occurring as the weak limit of the active axis.
For the first step, a is the index of the last action. -/
theorem weak_last (hi : ShiftInvariant μ) (u v : Hilb μ) :
    Tendsto (fun g => ⟪u,Backward.U (hi (axis k a g)) v⟫) (p : Filter Gamma)
      (𝓝 ⟪u,Q ((S.measurable L).comp start_meas).comap_le v⟫) := by
  let D := ((S.measurable L).comp start_meas).comap_le
  let T g := hi (axis k a g)
  have hm {B : Set (ShiftSpace k)} (hb : MeasurableSet B) :
      Tendsto (fun g => ⟪u,Moments.pull (T g) (mark μ hb)⟫) (p : Filter Gamma)
        (𝓝 ⟪u,Q D (mark μ hb)⟫) := by
    refine all_generator.weak (μ := μ) (c := 1) zero_lt_one ?_
      ((Q_norm D _).trans (mark_norm μ hb)) ?_ u
    · intro g
      rw [LinearIsometry.norm_map]
      exact mark_norm μ hb
    intro A ha
    refine (rectangle L S (all_generator.meas ha) hb).congr' (Eventually.of_forall ?_)
    intro g
    have he : Moments.pull (T g) (mark μ hb) = mark μ (hb.preimage (T g).measurable) :=
      pull_ind (hx := T g) hb
    dsimp only
    rw [he]
    exact (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (all_generator.meas ha) (hb.preimage (T g).measurable)).symm
  have h (z : Hilb μ) (g : Gamma) : ⟪z,collapse (T g) u⟫ = ⟪u,Moments.pull (T g) z⟫ := by
    rw [real_inner_comm,inner_collapse]
  have ht (z : Hilb μ) : ⟪z,Q D u⟫ = ⟪u,Q D z⟫ := by
    rw [real_inner_comm,innerQ]
  have hv := all_generator.weak (μ := μ) (L := (p : Filter Gamma))
    (f := fun g => collapse (T g) u) (g := Q D u) (c := ‖u‖ + 1) (by positivity)
    (fun g => (collapse_norm (T g) u).trans (by linarith))
    ((Q_norm D u).trans (by linarith))
    (fun A ha => by simp only [h,ht]; exact hm (all_generator.meas ha)) v
  simp only [h,ht] at hv
  exact hv

/-- The range of this projection consists of all L² classes measurable
with respect to the label, including the null-set completion. -/
theorem range_iff (u : Hilb μ) :
    (∃ v : Hilb μ, Q ((S.measurable L).comp start_meas).comap_le v = u) ↔
      AEStronglyMeasurable[MeasurableSpace.comap (S.label L ∘ start) inferInstance]
        u (μ : Measure (ShiftSpace k)) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact Q_base _ _
  · intro h
    exact ⟨u,Moments.Q_fix _ h⟩

end Szemeredi.Graph.Suffix.First
