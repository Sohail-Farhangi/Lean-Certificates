module

public import Szemeredi.MomentsEven
public import Szemeredi.MomentsKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {I : Type} [Fintype I]

attribute [local instance] Ultrafilter.mul

open Szemeredi.Seeds.Grid (Noise noise Full Source gridRef grow grow_meas grow_apply grow_elevate
  elevate onlyA onlyA_iff active node_wf child child_lt reindex reindex_val)
open Szemeredi.Graph.Hierarchy (Keys)
open Sections (block Local)

variable {K : Keys ρ} {A : Finset (Node d)}


/-! ## Integrating the auxiliary nodes on the countable array -/

theorem GridLaw.self (H : GridLaw ρ ν α β) : GridLaw ρ ρ α α :=
  ⟨H.reference,H.reference 0,fun s _ => H.reference s,H.reference_fresh,
    fun j _ => H.reference_fresh j,H.exchange⟩

theorem hierarchy_reference (h : Hierarchy ρ ν) : Hierarchy ρ ρ := by
  refine ⟨h.relative,?_,fun _ => rfl⟩
  intro j i hi
  obtain ⟨f,hf,hr,_⟩ := h.restrict j i hi
  exact ⟨f,hf,hr,hr⟩

variable (hp : MeasurePreserving (grow K)
    ((α : Measure (Full d X)).prod (noise (Node d))) (α : Measure (Full d X)))

def growMean (K : Keys ρ) (P : Full d X → ℝ) (x : Full d X) :=
  ∫ t, P (grow K (x,t)) ∂noise (Node d)

theorem growMean_meas (K : Keys ρ) {P : Full d X → ℝ} (hP : Measurable P) :
    Measurable (growMean K P) :=
  (hP.comp (grow_meas K)).stronglyMeasurable.integral_prod_right'.measurable

theorem block_growing (K : Keys ρ) (s : I → Fin d → ℕ)
    (g : I → Cell (Face d) X → ℝ) :
    block (noise (Node d)) (growing K s g) =
      growMean K (fun x => ∏ i, g i (view (s i) x)) ∘ baseGrid := rfl

include hp in
theorem growth_conditional {s : I → Fin d → ℕ} {g : I → Cell (Face d) X → ℝ}
    (ha : ∀ i, inside (s i) ⊆ (A : Set (Node d)))
    (hm : ∀ i, Measurable (g i)) (hb : ∀ i x, ‖g i x‖ ≤ 1) :
    Conditional α (evenPart A) (fun x => ∏ i, g i (view (s i) x))
      (block (noise (Node d)) (growing K s g)) := by
  have hP : Measurable (fun x => ∏ i, g i (view (s i) x)) :=
    Sections.prod_meas _ (fun i => (hm i).comp (view_meas _))
  have hi : Integrable (fun x => ∏ i, g i (view (s i) x)) (α : Measure (Full d X)) :=
    Integrable.of_bound hP.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => Sections.prod_bound _ fun i => hb i _)
  exact conditional_extension hp baseGrid_meas (baseGrid_grow K) (F := growMean K (fun x => ∏ i, g i (view (s i) x))) hP hi
    (evenPart_info X A) (local_on_kept (τ := noise (Node d)) (growing_local K ha hm hb))
    (fun _ => rfl)

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

include hp in
theorem baseGrid_graph (D : FaceAction S (Face d) X) (q : Ultrafilter S) :
    MeasurePreserving (Prod.map baseGrid baseGrid) (measureGraph (replicate D) q α)
      (measureGraph (replicate D) q α) := by
  refine Motion.project (D := whole (replicate D)) (E := whole (replicate D)) q
    (continuous_pi fun i => continuous_apply (elevate i))
    (base_preserving hp baseGrid_meas (baseGrid_grow K)) ?_
  intro s x
  funext i
  change D.act s (support (elevate i)) _ = D.act s (support i) _
  rw [support_elevate]
  rfl

include hp in
theorem stationary_base {f : Full d X → ℝ} (hf : Measurable f)
    (h : Stationary (replicate D) q α (f ∘ baseGrid)) :
    Stationary (replicate D) q α f := by
  have hm := baseGrid_graph hp D q
  have he := (ae_map_iff hm.measurable.aemeasurable
    (measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd))).mpr h
  rwa [hm.map_eq] at he

variable [StandardBorelSpace X] [Nonempty X]
    (hr : D.consistent ρ) (ht : D.motion.Sends ρ ρ q)

set_option maxHeartbeats 1600000 in
include hp in
/-- The conditional moment of an arbitrary finite product on the full
array, retaining all distinguished indices and refreshing exactly the
auxiliary nodes, is stationary on the distinguished graph. -/
theorem growth_stationary (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (hi : q * q = q) (s : I → Fin d → ℕ) {g : I → Cell (Face d) X → ℝ}
    (hg : ∀ i, Measurable[((D.proper hr).join ht).factor] (g i)) (hb : ∀ i x, ‖g i x‖ ≤ 1) :
    Stationary (replicate D) q α (growMean K (fun x => ∏ i, g i (view (s i) x))) := by
  classical
  obtain ⟨A,hA,_,ha⟩ := window_exists s
  have ht' := H.self.assumptions (hierarchy_reference h) hr hr ht ht hi s
  have hm (i : I) := (hg i).mono ((D.proper hr).join ht).factor_le le_rfl
  have hloc (i : I) : Measurable[field X (inside (s i))] (g i ∘ view (s i)) := by
    rw [field_view]
    exact (hm i).comp (measurable_iff_comap_le.mpr le_rfl)
  have sr := stationary_views hr ht s (fun i => H.reference (s i)) hg
  have h₀ := Reduced.start hloc (fun i x => hb i _) ha rfl sr sr
  have h₁ := h₀.run ht' hA (evenPart_lower hA) (evenPart_sub A)
    (fun j _ _ => H.reference_fresh j)
  have h₂ := h₁.version ht' (evenPart_lower hA) (growing_local K ha hm hb)
    (growth_conditional hp ha hm hb)
  exact stationary_base hp (growMean_meas K (Sections.prod_meas _
    (fun i => (hm i).comp (view_meas _)))) h₂

end Szemeredi.Moments.Grid
