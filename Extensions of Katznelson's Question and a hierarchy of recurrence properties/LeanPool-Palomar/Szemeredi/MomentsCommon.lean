module

public import Szemeredi.MomentsReplica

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


/-! ## The conditional moment theorem on a replicated array -/

theorem window_exists (s : I → Fin d → ℕ) :
    ∃ A : Finset (Node d), IsLowerSet (A : Set (Node d)) ∧
      inside 0 ⊆ (A : Set (Node d)) ∧ ∀ i, inside (s i) ⊆ (A : Set (Node d)) := by
  classical
  have h : (inside 0 ∪ ⋃ i, inside (s i)).Finite :=
    (finite_range (cell 0)).union (finite_iUnion fun i => finite_range (cell (s i)))
  refine ⟨h.toFinset,?_⟩
  rw [h.coe_toFinset]
  refine ⟨?_,subset_union_left,fun i => (subset_iUnion (fun i => inside (s i)) i).trans
    subset_union_right⟩
  rintro a b hb (ha|ha)
  · exact Or.inl (inside_lower _ hb ha)
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact Or.inr (mem_iUnion.mpr ⟨i,inside_lower _ hb hi⟩)

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable (hr : D.consistent ρ) (ht : D.motion.Sends ρ ρ q)

theorem stationary_views {γ : ProbabilityMeasure (Cell (Node d) X)} (s : I → Fin d → ℕ)
    (hm : ∀ i, MeasurePreserving (view (s i)) (γ : Measure (Cell (Node d) X))
      (ρ : Measure (Cell (Face d) X)))
    {g : I → Cell (Face d) X → ℝ}
    (hg : ∀ i, Measurable[((D.proper hr).join ht).factor] (g i)) :
    Stationary (replicate D) q γ (fun x => ∏ i, g i (view (s i) x)) := by
  have hv (i : I) : ∀ᵐ z ∂measureGraph (replicate D) q γ,
      g i (view (s i) z.1) = g i (view (s i) z.2) := by
    have mp := project_whole (p := cell (s i)) (D := replicate D) (E := D)
      q (hm i) (replicate_act D (s i))
    have hcut : ∀ r : ℚ, ∀ᵐ z ∂measureGraph (replicate D) q γ,
        g i (view (s i) z.1) < (r : ℝ) ↔ g i (view (s i) z.2) < (r : ℝ) := by
      intro r
      have h := (show ((D.proper hr).join ht).agreed (g i ⁻¹' Iio (r : ℝ)) from
        hg i measurableSet_Iio).2
      exact mp.quasiMeasurePreserving.ae h
    filter_upwards [ae_all_iff.mpr hcut] with t h
    by_contra he
    rcases lt_or_gt_of_ne he with hl | hu
    · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hl
      exact h₂.not_gt ((h r).mp h₁)
    · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hu
      exact h₂.not_gt ((h r).mpr h₁)
  filter_upwards [ae_all_iff.mpr hv] with t h
  exact Finset.prod_congr rfl fun i _ => h i

variable [StandardBorelSpace X] [Nonempty X]

set_option maxHeartbeats 1500000 in
/-- Conditional moments on the entire origin tuple, computed under the
reference and under the witness input, are a common measurable function.
That function is stationary on both graphs, even at the witness origin. -/
theorem GridLaw.common (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (hw : D.consistent ν) (hs : D.motion.Sends ν ρ q) (hi : q * q = q)
    (s : I → Fin d → ℕ) (hne : ∀ i, s i ≠ 0)
    {g : I → Cell (Face d) X → ℝ}
    (hg : ∀ i, Measurable[((D.proper hr).join ht).factor] (g i))
    (hb : ∀ i x, ‖g i x‖ ≤ 1) {P : Cell (Node d) X → ℝ}
    (he : P = fun x => ∏ i, g i (view (s i) x)) :
    ∃ f : Cell (Face d) X → ℝ, Measurable f ∧ MemLp f 2 (ρ : Measure (Cell (Face d) X)) ∧
      Stationary (replicate D) q α (f ∘ view 0) ∧ Stationary (replicate D) q β (f ∘ view 0) ∧
      (α : Measure (Cell (Node d) X))[P | observed (view 0)] =ᵐ[(α : Measure _)] f ∘ view 0 ∧
      (β : Measure (Cell (Node d) X))[P | observed (view 0)] =ᵐ[(β : Measure _)] f ∘ view 0 := by
  classical
  obtain ⟨A,ha,hb',hk⟩ := window_exists s
  let B := (finite_range (cell (0 : Fin d → ℕ))).toFinset
  have heB : (B : Set (Node d)) = inside 0 := Finite.coe_toFinset _
  have hB : IsLowerSet (B : Set (Node d)) := heB.symm ▸ inside_lower 0
  have hsub : B ⊆ A := by
    change (B : Set (Node d)) ⊆ _
    rwa [heB]
  have hfr : ∀ j ∈ A, j ∉ B → FreeOn β j := by
    intro j _ hj
    exact inside_fresh H (by rwa [← heB])
  let u (i : I) := g i ∘ view (s i)
  have hm : ∀ i, Measurable[field X (inside (s i))] (u i) := by
    intro i
    rw [field_view]
    exact ((hg i).mono ((D.proper hr).join ht).factor_le le_rfl).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have sr : Stationary (replicate D) q α P := by
    rw [he]
    exact stationary_views hr ht s (fun i => H.reference (s i)) hg
  have sw : Stationary (replicate D) q β P := by
    rw [he]
    exact stationary_views hr ht s (fun i => H.off _ (hne i)) hg
  obtain ⟨F,hF,bF,sF,wF,cF,dF⟩ := finite_moments (H.assumptions h hr hw ht hs hi s)
    ha hB hsub hfr hm (fun i x => hb i _) hk he sr sw
  unfold Conditional at cF dF
  rw [heB,field_view] at hF cF dF
  obtain ⟨f,hf,ef⟩ := hF.stronglyMeasurable.exists_eq_measurable_comp
  subst F
  refine ⟨f,hf.measurable,?_,sF,wF,cF,dF⟩
  have hp : MeasurePreserving (view 0) (α : Measure (Cell (Node d) X))
      (ρ : Measure (Cell (Face d) X)) := H.reference 0
  rw [← hp.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable hp.measurable.aemeasurable]
  exact MemLp.of_bound (hf.measurable.comp hp.measurable).aestronglyMeasurable 1 (Eventually.of_forall bF)

end Szemeredi.Moments.Grid
