module
public import Szemeredi.GraphJoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Suffix

open Replicas

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    (L : Level D μ a) (S : Selected D a p)

/-! # Attaching one row on an arbitrary infinite auxiliary part -/

set_option maxHeartbeats 1200000
namespace Entry
open Parts MeasurableSpace
variable {L S} (R : Entry L S α β) {B : Set ℕ}

omit [Nonempty Y] in
theorem layer_action (g : Axes k) (j : Face (d+1)) :
    Measurable[layers (S.label L) B j,layers (S.label L) B j] (L.exterior.lift g) := by
  by_cases hj : star j
  · rw [show layers (S.label L) B j =
        scope (id : Cell (Face d) Y → Cell (Face d) Y) B (tail j) by simp [layers,Split.combined,hj]]
    exact Replicas.stable (L.exterior.ref g).measurable (L.exterior.read_lift g)
  · rw [show layers (S.label L) B j = scope (S.label L) B (tail j)
        by simp [layers,Split.combined,hj]]
    apply Replicas.stable (roll_meas g)
    intro s z
    rw [L.exterior.read_lift,S.equivariant]

omit [Nonempty Y] in
theorem read_row (hB : B.Nonempty) (i : Fin d) :
    Measurable[layers (S.label L) B (opposite i.succ)] (fun z => D.rows (view 0 z) i) := by
  rw [show layers (S.label L) B (opposite i.succ) =
        scope (id : Cell (Face d) Y → Cell (Face d) Y) B (opposite i).val
        by simp [opposite_succ,layers,Split.combined]]
  unfold Diagram.rows
  rw [L.geometry]
  exact (D.meas i).comp (read_old i hB)

theorem draw_local :
    Measurable[(layers (S.label L) B (topFace d)).prod inferInstance]
      (fun z => R.sample.draw (originLabel L S z.1,z.2)) := by
  have h : Measurable[layers (S.label L) B (topFace d)] (originLabel L S) := by
    rw [show layers (S.label L) B (topFace d) = scope (S.label L) B Finset.univ
        by simp [topFace,opposite_zero,layers,Split.combined]]
    exact scope_read (fun i => Or.inr ⟨Finset.mem_univ i,rfl⟩)
  exact R.sample.hf.comp (h.prodMap measurable_id)

omit [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y] in
theorem stack_mp (β : ProbabilityMeasure (space d Y)) :
    MeasurePreserving (stack L) (β : Measure _) (wit L β : Measure _) := ⟨stack_meas L,rfl⟩

set_option maxHeartbeats 1200000 in
def adjoin (i₀ : Fin d) (hB : B.Infinite) (h0 : 0 ∉ B)
    (H : Split (α : Measure _) (scope id B) (scope (S.label L) B)) :
    Adjoin (space d Y) μ d a := by
  have hle (i) : layers (S.label L) B i ≤ (inferInstance : MeasurableSpace (space d Y)) :=
    (H.combined_le i).trans (H.le _)
  refine {
    base := α
    M := layers (S.label L) B
    le := hle
    cg := region_cg
    mono := H.combined_mono
    rel := H.hierarchy
    ρ := R.ref
    ω := wit L β
    draw := fun z => R.sample.draw (originLabel L S z.1,z.2)
    local_draw := R.draw_local
    sampling := R.sample.drawn measurable_origin
    labels := label_agree (S.measurable L) h0 R.paired.symm
    old := ?_
    T := L.exterior.lift
    ht := L.exterior.lift_one
    hm := L.exterior.lift_mul
    stable := layer_action
    ref := R.ref_act i₀
    wit := R.wit_act i₀
    row := fun i z => D.rows (view 0 z) i
    read := read_row hB.nonempty
    equiv := ?_
    diag := ?_
    mp := ?_ }
  · intro i hi A hA
    obtain ⟨r,hr⟩ := old_region (S.measurable L) hi h0
    have ha := restricted (reference R.grid) (witness R.grid) r
    rw [← (stack_mp (L := L) β).map_eq,Measure.map_apply (stack_meas L) (measurable_fst (hle i _ hA))]
    exact ha _ (hr _ hA)
  · intro g i
    filter_upwards [(R.grid.reference 0).quasiMeasurePreserving.ae (row_equiv L g i)] with z hz
    rw [L.exterior.read_lift]
    exact hz
  · rw [← (stack_mp (L := L) β).map_eq]
    have hm : MeasurableSet {z : film d k Y | ∀ i, D.rows (view 0 z.1) i = z.2} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((measurable_pi_apply i).comp (D.rows_meas.comp ((view_meas _).comp measurable_fst))) measurable_snd
    exact (ae_map_iff (stack_meas L).aemeasurable hm).mpr
      (R.grid.witness.quasiMeasurePreserving.ae L.diagonal.equal)
  · refine ⟨measurable_snd,?_⟩
    rw [← (stack_mp (L := L) β).map_eq,Measure.map_map measurable_snd (stack_meas L)]
    exact (L.diagonal.mp.comp R.grid.witness).map_eq

end Entry
end Suffix
end Szemeredi.Graph
