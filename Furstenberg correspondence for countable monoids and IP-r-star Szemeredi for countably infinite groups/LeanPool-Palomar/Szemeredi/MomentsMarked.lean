module

public import Szemeredi.MomentsGrowth
public import Szemeredi.ArrayGrowLaw
public import Szemeredi.ArrayJoint
public import Szemeredi.ArrayCylinder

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
  {Z M : Type} [MeasurableSpace Z] [MeasurableSpace M]
  {L : Cell (Face d) X → Z} {Λ : Measure M} {O V : M → Cell (Node d) X}

attribute [local instance] Ultrafilter.mul

open Szemeredi.Seeds.Grid (Noise noise Full Source gridRef grow grow_meas grow_apply grow_elevate
  elevate onlyA onlyA_iff active node_wf child child_lt reindex reindex_val)
open Szemeredi.Graph.Hierarchy (Keys)
open Sections (block Local)

variable (K : Keys ρ)
open Szemeredi.Graph (cylinders cylinders_gen)
open Szemeredi.Graph.Lift (marked mass marked_eq)
open Szemeredi.Seeds.Grid (grow_mp gridLaw)
open Szemeredi.Seeds (bit)


/-! ## The full marked law of stationary labels -/

def allLabels (L : Cell (Face d) X → Z) (x : Full d X) (s : Fin d → ℕ) := L (view s x)

theorem allLabels_meas (hl : Measurable L) : Measurable (allLabels L) :=
  Measurable.of_eval fun s => hl.comp (view_meas s)

def grownLabels (L : Cell (Face d) X → Z) (O : M → Full d X) (z : M × Noise d) :=
  allLabels L (grow K (O z.1,z.2))

theorem grownLabels_meas (hl : Measurable L) (ho : Measurable O) :
    Measurable (grownLabels K L O) :=
  (allLabels_meas hl).comp ((grow_meas K).comp (ho.prodMap measurable_id))

omit [MeasurableSpace M] [MeasurableSpace Z] in
theorem growth_mass (L : Cell (Face d) X → Z) (O : M → Full d X) (C : Set ((Fin d → ℕ) → Z)) :
    mass (noise (Node d)) (grownLabels K L O) C =
      growMean K (bit (allLabels L ⁻¹' C)) ∘ O := by
  funext z
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change bit (grownLabels K L O ⁻¹' C) (z,t) = bit (allLabels L ⁻¹' C) (grow K (O z,t))
  by_cases h : allLabels L (grow K (O z,t)) ∈ C
  · rw [bit,bit,indicator_of_mem (show (z,t) ∈ grownLabels K L O ⁻¹' C from h),
      indicator_of_mem (show grow K (O z,t) ∈ allLabels L ⁻¹' C from h)]
    rfl
  rw [bit,bit,indicator_of_notMem (show (z,t) ∉ grownLabels K L O ⁻¹' C from h),
    indicator_of_notMem (show grow K (O z,t) ∉ allLabels L ⁻¹' C from h)]

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable [StandardBorelSpace X] [Nonempty X]
    (hr : D.consistent ρ) (ht : D.motion.Sends ρ ρ q)

theorem cylinder_stationary (h : Hierarchy ρ ν) (hi : q * q = q)
    (hl : Measurable[((D.proper hr).join ht).factor] L)
    {C : Set ((Fin d → ℕ) → Z)} (he : C ∈ cylinders (Fin d → ℕ) Z) :
    Stationary (replicate D) q (gridRef K) (growMean K (bit (allLabels L ⁻¹' C))) := by
  classical
  obtain ⟨I,A,hA,rfl⟩ := he
  let s : I → Fin d → ℕ := fun i => i.val
  let g (i : I) := bit (L ⁻¹' A i)
  have hg (i : I) : Measurable[((D.proper hr).join ht).factor] (g i) := by
    let _ : MeasurableSpace (Cell (Face d) X) := ((D.proper hr).join ht).factor
    exact measurable_const.indicator (hl (hA i))
  have hb (i : I) (x : Cell (Face d) X) : ‖g i x‖ ≤ 1 := by
    by_cases he : x ∈ L ⁻¹' A i <;> simp [g,bit,he]
  have he : bit (allLabels L ⁻¹' {z | ∀ i : I, z i.val ∈ A i}) =
      fun x => ∏ i, g i (view (s i) x) := by
    funext x
    by_cases hu : ∀ i : I, view (s i) x ∈ L ⁻¹' A i
    · rw [bit,indicator_of_mem hu]
      exact (Finset.prod_eq_one (fun i _ => indicator_of_mem (hu i) _)).symm
    · rw [bit,indicator_of_notMem hu]
      obtain ⟨i,hi'⟩ := not_forall.mp hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  rw [he]
  exact growth_stationary (grow_mp K) hr ht (gridLaw K h) h hi s hg hb

variable [IsProbabilityMeasure Λ]

/-- The distinguished marks may contain arbitrarily many extra coordinates.
It suffices that their readouts have the distinguished graph law. All
distinguished and all auxiliary indices remain in the resulting array. -/
theorem marked_labels (h : Hierarchy ρ ν) (hi : q * q = q)
    (hl : Measurable[((D.proper hr).join ht).factor] L)
    (hm : MeasurePreserving (fun z => (O z,V z)) Λ
      (measureGraph (replicate D) q (gridRef K))) :
    marked Λ (noise (Node d)) (grownLabels K L O) =
      marked Λ (noise (Node d)) (grownLabels K L V) := by
  have hL := hl.mono ((D.proper hr).join ht).factor_le le_rfl
  refine marked_eq cylinders_gen (grownLabels_meas K hL (measurable_fst.comp hm.measurable))
    (grownLabels_meas K hL (measurable_snd.comp hm.measurable)) ?_
  intro C hC
  rw [growth_mass, growth_mass]
  exact hm.quasiMeasurePreserving.ae (cylinder_stationary K hr ht h hi hl hC)

end Szemeredi.Moments.Grid
